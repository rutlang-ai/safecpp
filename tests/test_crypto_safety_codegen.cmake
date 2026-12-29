set(source "${CMAKE_CURRENT_BINARY_DIR}/crypto_safety_codegen.cc")
file(WRITE "${source}" [=[
#include "safecpp/crypto_safety.h"

extern "C" bool ct_eq(const safecpp::u8* a, const safecpp::u8* b, size_t n) noexcept {
    return safecpp::constant_time_equal(a, b, n);
}

extern "C" bool ct_zero(const safecpp::u8* a, size_t n) noexcept {
    return safecpp::constant_time_is_zero(a, n);
}

extern "C" safecpp::u64 ct_sel(bool cond, safecpp::u64 a, safecpp::u64 b) noexcept {
    return safecpp::constant_time_select(cond, a, b);
}

extern "C" void wipe_bytes(safecpp::u8* p, size_t n) noexcept {
    safecpp::secure_zero(p, n);
}

extern "C" void wipe_obj(safecpp::u64& x) noexcept {
    safecpp::secure_zero_object(x);
}
]=])

foreach(opt IN ITEMS -O2 -O3)
    execute_process(
        COMMAND "${COMPILER}" -std=c++23 "${opt}" -fno-exceptions -fno-rtti
                -I "${INCLUDE_DIR}" -S -emit-llvm "${source}" -o -
        OUTPUT_VARIABLE ir
        COMMAND_ERROR_IS_FATAL ANY
    )
    if(NOT ir MATCHES "store volatile i8 0")
        message(FATAL_ERROR "LLVM DSE eliminated volatile secure_zero at ${opt}")
    endif()
    if(NOT ir MATCHES "call .* asm sideeffect")
        message(FATAL_ERROR "Expected inline asm optimization barrier in crypto_safety IR at ${opt}")
    endif()
    foreach(sym IN ITEMS "@memcmp" "@bcmp" "@strcmp" "@memset" "@malloc" "@free" "@calloc"
                         "@realloc" "@_Znw" "@_Zdl" "@__cxa_")
        if(ir MATCHES "${sym}")
            message(FATAL_ERROR "Unexpected runtime/stdlib call ${sym} in crypto_safety IR at ${opt}")
        endif()
    endforeach()
endforeach()
