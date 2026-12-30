import Tally.Exp

/-!
# Looking rows up in a table

A table is a list of columns; row `j` consists of lane `j` of every column. A `Net` moves rows around in
`log`-many layers. In each layer, a hint bit per lane says whether the lane takes another lane's row. Whatever
the hints say, every lane ends up with a copy of some row of the table (or with zeros). So the hints need no
checking beyond that; the caller only has to look at the rows that arrive.
-/
namespace Tally

/-- the layers, each with the column that holds its hints and the position of its bit there -/
abbrev Net := List (Nat × Nat × Layer)

/-- the masks for one layer: all ones in marked lanes -/
def Layer.mask (v o M l : Nat) : Nat := ((M >>> l) &&& o) * (2^(v+1) - 1)

def Net.route (v o : Nat) : Net → List Nat → (List Nat → Bool) → Bool
  | [], Xs, k => k Xs
  | (M, l, y) :: net, Xs, k => match y with
    | .shr s => shareMap (fun X => X >>> ((v+1)*s)) Xs fun Xs => route v o net Xs k
    | .hi s => Nat.ble l v && share (Layer.mask v o M l) fun m =>
        shareMap (fun X => X ^^^ ((X ^^^ (X >>> ((v+1)*s))) &&& m)) Xs fun Xs => route v o net Xs k
    | .lo s => Nat.ble l v && share (Layer.mask v o M l) fun m =>
        shareMap (fun X => X ^^^ ((X ^^^ (X <<< ((v+1)*s))) &&& m)) Xs fun Xs => route v o net Xs k
    | .swap s => Nat.ble l v && share (Layer.mask v o M l) fun m => Nat.beq (m &&& (m <<< ((v+1)*s))) 0 &&
        shareMap (fun X => (X ^^^ (X >>> ((v+1)*s))) &&& m) Xs fun Ts =>
        route v o net (List.zipWith (fun X T => (X ^^^ T) ^^^ (T <<< ((v+1)*s))) Xs Ts) k

variable {v n : Nat}

/-- `r` is a row of the table `Xs`, or zero -/
def FromRow (v : Nat) (Xs : List Nat) (r : Nat → Nat) : Prop :=
  (∀ c, r c = 0) ∨ ∃ j, ∀ c, r c = lane v (Xs.getD c 0) j

theorem getD_map {f : Nat → Nat} (hf : f 0 = 0) (l : List Nat) (i : Nat) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]

theorem mask_lane {M l : Nat} (hl : l ≤ v) (i : Nat) :
    lane v (Layer.mask v (pack v (fun _ => 1) n) M l) i = 0 ∨ lane v (Layer.mask v (pack v (fun _ => 1) n) M l) i = 2^(v+1) - 1 := by
  have e : (M >>> l) &&& pack v (fun _ => 1) n = pack v (fun t => lane v M t / 2^l % 2) n := by
    rw [← pack_bit (by omega) (fun t _ => lane_lt M t), pack_lane, ← Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_and_distrib, Nat.and_assoc]
    congr 1
    have h1 : pack v (fun _ => 1) n < 2^((v+1)*n) := pack_lt fun _ _ => one_lt_width
    have h2 : (2^((v+1)*n) - 1) >>> l &&& pack v (fun _ => 1) n = pack v (fun _ => 1) n := by
      have ha : pack v (fun _ => 1) n = pack v (fun _ => 2^l) n >>> l := by
        rw [Nat.shiftRight_eq_div_pow, pack_congr (f := fun _ => 2^l) (g := fun _ => 2^l * 1) (fun _ _ => (Nat.mul_one _).symm),
          pack_div (Nat.two_pow_pos l)]
      have hb : pack v (fun _ => 2^l) n < 2^((v+1)*n) := pack_lt fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)
      rw [ha, ← Nat.shiftRight_and_distrib, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    exact h2.symm
  rw [Layer.mask, e, Nat.mul_comm, pack_mul, lane_pack (fun t _ => mask_lt _)]
  split
  · rcases Nat.mod_two_eq_zero_or_one (lane v M i / 2^l) with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr (Nat.mul_one _)
  · exact .inl rfl

theorem copy_lane {x y m : Nat} (hx : x < 2^(v+1)) (hy : y < 2^(v+1)) (hm : m = 0 ∨ m = 2^(v+1) - 1) :
    x ^^^ ((x ^^^ y) &&& m) = if m = 0 then x else y := by
  rcases hm with h | h
  · simp [h]
  · have := half_lt (v := v); have := half_pos v
    rw [ite_eq_right (by omega), h, and_full (Nat.xor_lt_two_pow hx hy), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Routing copies rows. -/
theorem Net.route_sound {k : List Nat → Bool} (net : Net) : ∀ (Xs : List Nat), net.route v (pack v (fun _ => 1) n) Xs k = true →
    ∃ Ys, k Ys = true ∧ ∀ i, FromRow v Xs fun c => lane v (Ys.getD c 0) i := by
  induction net with
  | nil => intro Xs H; exact ⟨Xs, H, fun i => .inr ⟨i, fun _ => rfl⟩⟩
  | cons a net ih =>
    obtain ⟨M, l, y⟩ := a
    intro Xs H
    -- one layer that copies rows, followed by the others
    have step : ∀ Xs', route v (pack v (fun _ => 1) n) net Xs' k = true →
        (∀ i, FromRow v Xs fun c => lane v (Xs'.getD c 0) i) →
        ∃ Ys, k Ys = true ∧ ∀ i, FromRow v Xs fun c => lane v (Ys.getD c 0) i := by
      intro Xs' H' h
      obtain ⟨Ys, hk, hY⟩ := ih Xs' H'
      refine ⟨Ys, hk, fun i => ?_⟩
      rcases hY i with h0 | ⟨j, hj⟩
      · exact .inl h0
      · rcases h j with h0 | ⟨j', hj'⟩
        · exact .inl fun c => (hj c).trans (h0 c)
        · exact .inr ⟨j', fun c => (hj c).trans (hj' c)⟩
    cases y with
    | shr s =>
      simp only [route, shareMap_eq] at H
      exact step _ H fun i => .inr ⟨i+s, fun c => by dsimp only; rw [getD_map (by simp), lane_shr]⟩
    | hi s =>
      simp only [route, shareMap_eq, share_eq, Bool.and_eq_true, Nat.ble_eq] at H
      refine step _ H.2 fun i => ?_
      have hm := mask_lane (n := n) (M := M) H.1 i
      refine .inr ⟨if lane v (Layer.mask v (pack v (fun _ => 1) n) M l) i = 0 then i else i+s, fun c => ?_⟩
      dsimp only; rw [getD_map (f := fun X => X ^^^ ((X ^^^ (X >>> ((v+1)*s))) &&& Layer.mask v (pack v (fun _ => 1) n) M l)) (by simp),
        lane_xor, lane_and, lane_xor, lane_shr, copy_lane (lane_lt _ _) (lane_lt _ _) hm]
      split <;> rfl
    | lo s =>
      simp only [route, shareMap_eq, share_eq, Bool.and_eq_true, Nat.ble_eq] at H
      refine step _ H.2 fun i => ?_
      have hm := mask_lane (n := n) (M := M) H.1 i
      have e : ∀ c, lane v ((Xs.map fun X => X ^^^ ((X ^^^ (X <<< ((v+1)*s))) &&& Layer.mask v (pack v (fun _ => 1) n) M l)).getD c 0) i
          = if lane v (Layer.mask v (pack v (fun _ => 1) n) M l) i = 0 then lane v (Xs.getD c 0) i
            else if i < s then 0 else lane v (Xs.getD c 0) (i-s) := fun c => by
        rw [getD_map (f := fun X => X ^^^ ((X ^^^ (X <<< ((v+1)*s))) &&& Layer.mask v (pack v (fun _ => 1) n) M l)) (by simp),
          lane_xor, lane_and, lane_xor, lane_shl, copy_lane (lane_lt _ _) (by split; exact half_pos _; exact lane_lt _ _) hm]
      by_cases h0 : lane v (Layer.mask v (pack v (fun _ => 1) n) M l) i = 0
      · exact .inr ⟨i, fun c => by dsimp only; rw [e, ite_eq_left h0]⟩
      · by_cases hi : i < s
        · exact .inl fun c => by dsimp only; rw [e, ite_eq_right h0, ite_eq_left hi]
        · exact .inr ⟨i-s, fun c => by dsimp only; rw [e, ite_eq_right h0, ite_eq_right hi]⟩
    | swap s =>
      simp only [route, shareMap_eq, share_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at H
      obtain ⟨hl, hd, H⟩ := H
      refine step _ H fun i => ?_
      have hm := mask_lane (n := n) (M := M) hl
      have hd := congrArg (lane v · i) hd
      simp only [lane_and, lane_shl, lane_zero_left] at hd
      generalize Layer.mask v (pack v (fun _ => 1) n) M l = m at *
      have hf := half_pos (v+1); have hw := one_lt_width (v := v)
      have e : ∀ c, lane v ((List.zipWith (fun X T => (X ^^^ T) ^^^ (T <<< ((v+1)*s))) Xs
            (Xs.map fun X => (X ^^^ (X >>> ((v+1)*s))) &&& m)).getD c 0) i
          = (lane v (Xs.getD c 0) i ^^^ ((lane v (Xs.getD c 0) i ^^^ lane v (Xs.getD c 0) (i+s)) &&& lane v m i))
            ^^^ (if i < s then 0 else (lane v (Xs.getD c 0) (i-s) ^^^ lane v (Xs.getD c 0) i) &&& lane v m (i-s)) := fun c => by
        rw [List.zipWith_map_right, List.zipWith_self,
          getD_map (f := fun X => (X ^^^ ((X ^^^ (X >>> ((v+1)*s))) &&& m)) ^^^ (((X ^^^ (X >>> ((v+1)*s))) &&& m) <<< ((v+1)*s))) (by simp)]
        simp only [lane_xor, lane_and, lane_shr, lane_shl]
        split
        · rfl
        · rename_i h; rw [show i - s + s = i by omega]
      rcases hm i with hi | hi
      · by_cases hs : i < s
        · exact .inr ⟨i, fun c => by dsimp only; rw [e, hi, ite_eq_left hs]; simp⟩
        · rcases hm (i-s) with h | h
          · exact .inr ⟨i, fun c => by dsimp only; rw [e, hi, ite_eq_right hs, h]; simp⟩
          · exact .inr ⟨i-s, fun c => by
              dsimp only; rw [e, hi, ite_eq_right hs, h, and_full (Nat.xor_lt_two_pow (lane_lt _ _) (lane_lt _ _)), Nat.and_zero, Nat.xor_zero,
                Nat.xor_comm (lane _ _ (i-s)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩
      · refine .inr ⟨i+s, fun c => ?_⟩
        have h0 : (if i < s then 0 else (lane v (Xs.getD c 0) (i-s) ^^^ lane v (Xs.getD c 0) i) &&& lane v m (i-s)) = 0 := by
          split
          · rfl
          · rename_i hs
            rw [ite_eq_right hs, hi] at hd
            rcases hm (i-s) with h | h
            · rw [h, Nat.and_zero]
            · rw [h, Nat.and_self] at hd; omega
        dsimp only; rw [e, h0, Nat.xor_zero, hi, and_full (Nat.xor_lt_two_pow (lane_lt _ _) (lane_lt _ _)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end Tally
