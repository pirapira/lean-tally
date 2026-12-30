import TallyTest.Traced

/-! Bitwise operations (issue 6). -/

def xorshift (n x : Nat) : Nat := if n = 0 then x else
  let x := x ^^^ (x <<< 13) % 2^32
  let x := x ^^^ x >>> 17
  xorshift (n - 1) (x ^^^ (x <<< 5) % 2^32)
traced theorem xorshift_ok : xorshift 1000 1 = 269958183 := by tally
def bitsL (n a b : Nat) : Nat := if n = 0 then a else bitsL (n - 1) ((a ||| b &&& n) ^^^ (n <<< 3)) (b + 7)
traced theorem bits_ok : bitsL 1000 5 9 = 8191 := by tally
def popcount (n x a : Nat) : Nat := if n = 0 then a else popcount (n - 1) (x / 2) (a + if x.testBit 0 then 1 else 0)
traced theorem popcount_ok : popcount 64 0xdeadbeef 0 = 24 := by tally
-- the position of the bit varies
def popcount' (n x a : Nat) : Nat := if n = 0 then a else popcount' (n - 1) x (a + if x.testBit (n - 1) then 1 else 0)
traced theorem popcount'_ok : popcount' 64 0xdeadbeef 0 = 24 := by tally
