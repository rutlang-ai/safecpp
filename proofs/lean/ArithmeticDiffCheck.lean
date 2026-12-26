import ArithmeticBounds

open SafeCpp.ArithmeticBounds

private def fmtOptU64 : Option U64 → String
  | none => "NONE"
  | some v => s!"SOME {v.toNat}"

private def u64EdgeValues : List U64 :=
  [ 0#64
  , 1#64
  , 2#64
  , 7#64
  , 0x7fffffff#64
  , 0x80000000#64
  , 0xffffffff#64
  , 0x100000000#64
  , 0x7ffffffffffffffe#64
  , int64Max
  , int64Min
  , 0x8000000000000001#64
  , 0xfffffffffffffffe#64
  , 0xffffffffffffffff#64 ]

def main : IO UInt32 := do
  -- 1. try_u64_to_i64<INT64_MAX> and try_u64_to_i64<100>
  for maxB in [int64Max, 100#64, 0#64] do
    for v in u64EdgeValues do
      IO.println s!"try_u64_to_i64\t{maxB.toNat}\t{v.toNat}\t{fmtOptU64 (tryU64ToI64 maxB v)}"

  -- 2. try_signed_magnitude
  for neg in [false, true] do
    for mag in u64EdgeValues do
      IO.println s!"try_signed_magnitude\t{mag.toNat}\t{neg}\t{fmtOptU64 (trySignedMagnitude mag neg)}"

  -- 3. fits_bytes<i64> (64-bit size_t)
  for c in u64EdgeValues do
    for avail in [0#64, 1#64, 64#64, int64Max, 0xffffffffffffffff#64] do
      IO.println s!"fits_bytes_i64\t{c.toNat}\t{avail.toNat}\t{fitsBytesSigned64 c avail}"

  -- 4. try_add_to / try_subtract_from on u64
  for a in [0#64, 1#64, int64Max, int64Min, 0xfffffffffffffffe#64, 0xffffffffffffffff#64] do
    for b in [0#64, 1#64, 2#64, int64Max, int64Min, 0xffffffffffffffff#64] do
      IO.println s!"try_add_u64\t{a.toNat}\t{b.toNat}\t{fmtOptU64 (tryAddU64 a b)}"
      IO.println s!"try_sub_u64\t{a.toNat}\t{b.toNat}\t{fmtOptU64 (trySubU64 a b)}"

  -- 5. bounded_cstring_writer append guard (cap, len, n)
  for cap in [0#64, 1#64, 4#64, 16#64] do
    let w0 := writerInit cap
    for len in [0#64, 1#64, 3#64, 15#64] do
      if w0.valid && (len ≤ w0.maxLen) then
        let w := { w0 with len := len }
        for n in [0#64, 1#64, 2#64, 3#64, 16#64, int64Max, 0xffffffffffffffff#64] do
          IO.println s!"writer_can_append\t{cap.toNat}\t{len.toNat}\t{n.toNat}\t{writerCanAppend w n}"
      else if !w0.valid && len == 0#64 then
        for n in [0#64, 1#64] do
          IO.println s!"writer_can_append\t{cap.toNat}\t0\t{n.toNat}\t{writerCanAppend w0 n}"

  -- 6. Big-endian byte decoders
  let be16 := readBe16 0x12#8 0x34#8
  let be32 := readBe32 0x12#8 0x34#8 0x56#8 0x78#8
  let be64 := readBe64 0x01#8 0x23#8 0x45#8 0x67#8 0x89#8 0xab#8 0xcd#8 0xef#8
  IO.println s!"read_be16\t{be16.toNat}"
  IO.println s!"read_be32\t{be32.toNat}"
  IO.println s!"read_be64\t{be64.toNat}"
  return 0
