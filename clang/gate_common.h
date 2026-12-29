#pragma once

#include "clang/AST/ASTConsumer.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/raw_ostream.h"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace safecpp_plugin {

// Count each warning after visitor deduplication but before Clang decides
// whether and how to print it.
class GateWarnings {
    int64_t count = 0;

public:
    void report(clang::ASTContext& context,
                clang::SourceLocation loc,
                llvm::StringRef message,
                clang::CharSourceRange range = clang::CharSourceRange()) {
        ++count;
        auto& diagnostics = context.getDiagnostics();
        const auto id = diagnostics.getCustomDiagID(clang::DiagnosticsEngine::Warning, "%0");
        auto builder = diagnostics.Report(loc, id);
        builder << message;
        if (range.isValid()) builder << range;
    }

    void report(clang::ASTContext& context,
                clang::SourceLocation loc,
                llvm::StringRef message,
                clang::SourceRange range) {
        report(context, loc, message, clang::CharSourceRange::getTokenRange(range));
    }

    int64_t size() const { return count; }
};

inline bool path_has_prefix(llvm::StringRef path, llvm::StringRef prefix) {
    if (prefix.empty()) return false;
    if (!path.consume_front(prefix)) return false;
    return path.empty() || path.starts_with("/");
}

inline bool is_in_scope(clang::ASTContext& context,
                        llvm::StringRef checkout,
                        clang::SourceLocation loc) {
    if (loc.isInvalid()) return false;
    const auto& sm = context.getSourceManager();
    const auto exp = sm.getExpansionLoc(loc);
    if (exp.isInvalid() || sm.isInSystemHeader(exp)) return false;
    if (checkout.empty()) return true;
    const auto file = sm.getFileEntryRefForID(sm.getFileID(exp));
    if (!file) return false;
    const llvm::StringRef name = file->getName();
    const llvm::StringRef real_path = file->getFileEntry().tryGetRealPathName();
    return path_has_prefix(name, checkout) || path_has_prefix(real_path, checkout);
}

inline bool has_annotation(const clang::Decl* decl, llvm::StringRef tag) {
    if (!decl) return false;
    for (const auto* attr : decl->specific_attrs<clang::AnnotateAttr>()) {
        if (attr->getAnnotation() == tag) return true;
    }
    return false;
}

inline llvm::StringRef annotation_with_prefix(const clang::Decl* decl, llvm::StringRef prefix) {
    if (!decl) return {};
    for (const auto* attr : decl->specific_attrs<clang::AnnotateAttr>()) {
        llvm::StringRef ann = attr->getAnnotation();
        if (ann.consume_front(prefix)) return ann;
    }
    return {};
}

template <typename Visitor, bool (Visitor::*Finish)() = nullptr>
class GateAction : public clang::PluginASTAction {
    std::string checkout;
    bool report_completion = false;

    class Consumer : public clang::ASTConsumer {
        std::string checkout;
        bool report_completion;

    public:
        Consumer(std::string checkout, bool report_completion)
            : checkout(std::move(checkout)), report_completion(report_completion) {}

        void HandleTranslationUnit(clang::ASTContext& context) override {
            Visitor visitor(context, checkout);
            if (!visitor.TraverseDecl(context.getTranslationUnitDecl())) return;
            if constexpr (Finish != nullptr) {
                if (!(visitor.*Finish)()) return;
            }
            if (!report_completion) return;
            const auto& source = context.getSourceManager();
            const auto file = source.getFileEntryRefForID(source.getMainFileID());
            if (file) {
                llvm::errs() << "safecpp-uaf-complete: " << Visitor::gate_name << " "
                             << visitor.warnings.size() << " " << file->getName() << "\n";
            }
        }
    };

    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(clang::CompilerInstance&,
                                                          llvm::StringRef) override {
        return std::make_unique<Consumer>(checkout, report_completion);
    }

    bool ParseArgs(const clang::CompilerInstance&,
                   const std::vector<std::string>& args) override {
        if (args.size() > 2 || (args.size() == 2 && args[1] != "report-completion")) return false;
        if (!args.empty()) checkout = args.front();
        report_completion = args.size() == 2;
        return true;
    }
};

}  // namespace safecpp_plugin
