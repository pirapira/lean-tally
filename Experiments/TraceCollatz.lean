import Experiments.Base
open Lean
set_option autoImplicit false
def cols (k0 : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let mut K := #[]; let mut Ns := #[]; let mut A := #[]
  let mut k := k0; let mut n := k0; let mut a := 0
  for _ in [0:10000000] do
    K := K.push k; Ns := Ns.push n; A := A.push a
    if n = 1 then
      if k = 1 then break
      k := k - 1; n := k
    else if n % 2 = 1 then
      n := 3*n+1; a := a+1
    else
      n := n/2; a := a+1
  return (K.size, pack64 K, pack64 Ns, pack64 A)
abbrev W1 : Nat := 18446744073709551615
noncomputable def chk (R k0 r K N A : Nat) : Bool :=
  forceN (Nat.mul 64 R) fun bits => forceN (Nat.sub bits 64) fun bits1 =>
  forceN (Nat.sub (Nat.shiftLeft 1 bits) 1) fun full =>
  forceN (Nat.div full W1) fun ones => forceN (Nat.shiftLeft ones 63) fun H =>
  forceN (Nat.shiftLeft 1 bits1) fun M =>
  and (Nat.beq (Nat.land K H) 0) <| and (Nat.beq (Nat.land (Nat.mul N 4) H) 0) <| and (Nat.beq (Nat.land A H) 0) <|
  forceN (Nat.land (Nat.sub (Nat.lor (Nat.xor N ones) H) ones) H) fun ne =>            -- top bit set iff n ≠ 1
  forceN (Nat.mul (Nat.shiftRight ne 63) W1) fun Mne =>
  forceN (Nat.land N ones) fun odd => forceN (Nat.land (Nat.mul odd W1) Mne) fun Mo =>
  forceN (Nat.xor Mne Mo) fun Me => forceN (Nat.xor full Mne) fun M1 =>
  forceN (Nat.shiftRight K 64) fun K' => forceN (Nat.shiftRight N 64) fun N' => forceN (Nat.shiftRight A 64) fun A' =>
  and (Nat.beq (Nat.mod (Nat.sub K (Nat.land ones M1)) M) K') <|
  and (Nat.beq (Nat.mod (Nat.add A (Nat.land ones Mne)) M) A') <|
  and (Nat.beq (Nat.mod (Nat.lor (Nat.land M1 K') (Nat.lor (Nat.land Mo (Nat.add (Nat.mul 3 N) ones)) (Nat.land Me (Nat.shiftRight (Nat.sub N odd) 1)))) M) N') <|
  and (Nat.beq (Nat.mod K (Nat.succ W1)) k0) <| and (Nat.beq (Nat.mod N (Nat.succ W1)) k0) <| and (Nat.beq (Nat.mod A (Nat.succ W1)) 0) <|
  and (Nat.beq (Nat.shiftRight K bits1) 1) <| and (Nat.beq (Nat.shiftRight N bits1) 1) (Nat.beq (Nat.shiftRight A bits1) r)
def c3 := cols 3000
#kbench "SIMD trace collatz 3000 (215063 steps)" (chk (big% c3.1) 3000 215063 (big% c3.2.1) (big% c3.2.2.1) (big% c3.2.2.2))
#kbench "same, wrong result" (chk (big% c3.1) 3000 215064 (big% c3.2.1) (big% c3.2.2.1) (big% c3.2.2.2))
#kbench "same, tampered middle row" (chk (big% c3.1) 3000 215063 (big% c3.2.1) (big% (c3.2.2.1 ^^^ (2 <<< (64*100000)))) (big% c3.2.2.2))
#peakmem
