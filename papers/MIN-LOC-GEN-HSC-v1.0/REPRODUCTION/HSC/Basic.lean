/-
  MIN_LOC_GEN-P4B-P3 — H-SC end-to-end formalization.
  Module 1/6: ring geometry, offsets, function iteration, counting toolkit.
  Core Lean 4.36.0 only (no Mathlib, no external packages).
-/
namespace HSC

open Classical

/-! ## Directions and ring positions -/

/-- Direction of a letter: read left neighbour (`L`, i-1), right neighbour (`R`, i+1),
    or inactive (`off`). -/
inductive Dir where
  | L | R | off
  deriving DecidableEq, Repr

/-- Positions of a labelled ring with `N = n+1 ≥ 1` cells (`Z_N`). -/
abbrev Pos (n : Nat) := Fin (n+1)

/-- right neighbour `i+1 mod N` -/
def nxt {n : Nat} (i : Pos n) : Pos n :=
  if h : i.val < n then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩

/-- left neighbour `i-1 mod N` -/
def prv {n : Nat} (i : Pos n) : Pos n :=
  if h : i.val = 0 then ⟨n, by omega⟩ else ⟨i.val - 1, by omega⟩

theorem nxt_val {n : Nat} (i : Pos n) : (nxt i).val = if i.val = n then 0 else i.val + 1 := by
  have := i.isLt
  unfold nxt
  by_cases h : i.val < n
  · simp [h]; omega
  · simp [h]; omega

theorem prv_val {n : Nat} (i : Pos n) : (prv i).val = if i.val = 0 then n else i.val - 1 := by
  unfold prv
  by_cases h : i.val = 0 <;> simp [h]

theorem nxt_prv {n : Nat} (i : Pos n) : nxt (prv i) = i := by
  apply Fin.ext
  have := i.isLt
  rw [nxt_val, prv_val]
  by_cases h : i.val = 0
  · simp [h]
  · simp only [h, ite_false]; split <;> omega

theorem prv_nxt {n : Nat} (i : Pos n) : prv (nxt i) = i := by
  apply Fin.ext
  have := i.isLt
  rw [prv_val, nxt_val]
  by_cases h : i.val = n
  · simp [h]
  · simp [h]

theorem nxt_ne {n : Nat} (hn : 1 ≤ n) (i : Pos n) : nxt i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [nxt_val] at this
  split at this <;> omega

theorem prv_ne {n : Nat} (hn : 1 ≤ n) (i : Pos n) : prv i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [prv_val] at this
  split at this <;> omega

/-! ## Offsets: number of `nxt` steps from `lo` to `v` (cyclic intervals without `%`). -/

def off {n : Nat} (lo v : Pos n) : Nat :=
  if lo.val ≤ v.val then v.val - lo.val else v.val + (n+1) - lo.val

theorem off_lt {n : Nat} (lo v : Pos n) : off lo v < n + 1 := by
  have := lo.isLt; have := v.isLt
  unfold off; split <;> omega

theorem off_self {n : Nat} (lo : Pos n) : off lo lo = 0 := by
  unfold off; simp

theorem off_eq_zero {n : Nat} {lo v : Pos n} : off lo v = 0 ↔ v = lo := by
  have := lo.isLt; have := v.isLt
  constructor
  · intro h; apply Fin.ext; unfold off at h; split at h <;> omega
  · intro h; subst h; exact off_self _

theorem off_inj {n : Nat} {lo v w : Pos n} (h : off lo v = off lo w) : v = w := by
  have := lo.isLt; have := v.isLt; have := w.isLt
  apply Fin.ext; unfold off at h; split at h <;> split at h <;> omega

theorem off_nxt {n : Nat} (lo v : Pos n) :
    off lo (nxt v) = if off lo v = n then 0 else off lo v + 1 := by
  have := lo.isLt; have := v.isLt
  unfold off; rw [nxt_val]
  by_cases h1 : v.val = n <;> simp only [h1, ite_true, ite_false] <;>
    (split <;> split <;> (try split) <;> omega)

theorem off_prv {n : Nat} (lo v : Pos n) :
    off lo (prv v) = if off lo v = 0 then n else off lo v - 1 := by
  have := lo.isLt; have := v.isLt
  unfold off; rw [prv_val]
  by_cases h1 : v.val = 0 <;> simp only [h1, ite_true, ite_false] <;>
    (split <;> split <;> (try split) <;> omega)

theorem off_nxt_lo {n : Nat} (lo v : Pos n) :
    off (nxt lo) v = if off lo v = 0 then n else off lo v - 1 := by
  have := lo.isLt; have := v.isLt
  unfold off; rw [nxt_val]
  by_cases h1 : lo.val = n <;> simp only [h1, ite_true, ite_false] <;>
    (split <;> split <;> (try split) <;> omega)

/-- the position at offset `r` from `lo` -/
def posAt {n : Nat} (lo : Pos n) (r : Nat) (hr : r < n + 1) : Pos n :=
  ⟨if lo.val + r < n + 1 then lo.val + r else lo.val + r - (n+1), by have := lo.isLt; split <;> omega⟩

theorem off_posAt {n : Nat} (lo : Pos n) (r : Nat) (hr : r < n + 1) : off lo (posAt lo r hr) = r := by
  have := lo.isLt
  unfold off posAt; simp only
  split <;> split <;> omega

/-! ## Function iteration (own definition, core has no iterate lemma library) -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, b => b
  | m+1, b => f (iter f m b)

theorem iter_zero {α : Type} (f : α → α) (b : α) : iter f 0 b = b := rfl
theorem iter_succ {α : Type} (f : α → α) (m : Nat) (b : α) : iter f (m+1) b = f (iter f m b) := rfl

theorem iter_add {α : Type} (f : α → α) (m p : Nat) (b : α) :
    iter f (m + p) b = iter f m (iter f p b) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add, iter_succ, iter_succ, ih]

theorem iter_succ' {α : Type} (f : α → α) (m : Nat) (b : α) : iter f (m+1) b = iter f m (f b) := by
  rw [iter_add f m 1 b]; rfl

theorem iter_period {α : Type} (f : α → α) (p : Nat) (e : α) (hp : iter f p e = e) :
    ∀ q, iter f (p * q) e = e := by
  intro q
  induction q with
  | zero => simp [iter]
  | succ q ih => rw [Nat.mul_succ, Nat.add_comm, iter_add, ih, hp]

theorem iter_mod {α : Type} (f : α → α) (p : Nat) (e : α) (hp : iter f p e = e) (u : Nat) :
    iter f u e = iter f (u % p) e := by
  have h := Nat.div_add_mod u p
  conv => lhs; rw [← h]
  rw [Nat.add_comm, iter_add, iter_period f p e hp]

/-! ## Minimal / maximal witnesses (classical) -/

theorem exists_least (P : Nat → Prop) : ∀ r0, P r0 → ∃ r, P r ∧ ∀ r' < r, ¬ P r' := by
  intro r0
  induction r0 using Nat.strongRecOn with
  | _ r0 ih =>
    intro h
    by_cases hc : ∃ r' < r0, P r'
    · obtain ⟨r', hr', hp⟩ := hc; exact ih r' hr' hp
    · exact ⟨r0, h, fun r' hr' hp => hc ⟨r', hr', hp⟩⟩

/-- largest index below a bound satisfying `P` -/
theorem exists_greatest (P : Nat → Prop) :
    ∀ B, (∃ i < B, P i) → ∃ i < B, P i ∧ ∀ j, i < j → j < B → ¬ P j := by
  intro B
  induction B with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ B ih =>
    intro h
    by_cases hB : P B
    · exact ⟨B, by omega, hB, fun j h1 h2 => by omega⟩
    · have : ∃ i < B, P i := by
        obtain ⟨i, hi, hp⟩ := h
        refine ⟨i, ?_, hp⟩
        by_cases e : i = B
        · subst e; exact absurd hp hB
        · omega
      obtain ⟨i, hi, hp, hmax⟩ := ih this
      refine ⟨i, by omega, hp, fun j h1 h2 => ?_⟩
      by_cases e : j = B
      · subst e; exact hB
      · exact hmax j h1 (by omega)

/-! ## Counting positions -/

/-- number of `i < m` with `p i` -/
def cntN (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => cntN p m + (if p m then 1 else 0)

theorem cntN_le (p : Nat → Bool) (m : Nat) : cntN p m ≤ m := by
  induction m with
  | zero => simp [cntN]
  | succ m ih => simp only [cntN]; split <;> omega

theorem cntN_congr (p q : Nat → Bool) (m : Nat) (h : ∀ i, i < m → p i = q i) :
    cntN p m = cntN q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cntN]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem cntN_mono (p q : Nat → Bool) (m : Nat) (h : ∀ i, i < m → p i = true → q i = true) :
    cntN p m ≤ cntN q m := by
  induction m with
  | zero => simp [cntN]
  | succ m ih =>
    simp only [cntN]
    have := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    cases hp : p m <;> cases hq : q m <;> simp_all <;> omega

theorem cntN_split (p q : Nat → Bool) (m : Nat) :
    cntN p m = cntN (fun i => p i && q i) m + cntN (fun i => p i && !q i) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cntN]
    rw [ih]
    rcases Bool.eq_false_or_eq_true (p m) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (q m) with h2 | h2 <;> simp [h1, h2] <;> omega

theorem cntN_single (c m : Nat) : cntN (fun i => decide (i = c)) m = if c < m then 1 else 0 := by
  induction m with
  | zero => simp [cntN]
  | succ m ih =>
    simp only [cntN, ih]
    by_cases h1 : c < m
    · have : m ≠ c := by omega
      simp [h1, this]; omega
    · by_cases h2 : m = c
      · subst h2; simp
      · have : ¬ c < m + 1 := by omega
        simp [h1, h2, this]

theorem cntN_false (m : Nat) : cntN (fun _ => false) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cntN, ih]

theorem cntN_true (m : Nat) : cntN (fun _ => true) m = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cntN, ih]

/-- Boolean indicator of a Prop predicate on positions, extended by `false`. -/
noncomputable def bp {n : Nat} (P : Pos n → Prop) (i : Nat) : Bool :=
  if h : i < n + 1 then decide (P ⟨i, h⟩) else false

/-- number of positions satisfying `P` (classical) -/
noncomputable def cnt {n : Nat} (P : Pos n → Prop) : Nat := cntN (bp P) (n+1)

theorem cnt_le {n : Nat} (P : Pos n → Prop) : cnt P ≤ n + 1 := cntN_le _ _

theorem cnt_congr {n : Nat} (P Q : Pos n → Prop) (h : ∀ v, P v ↔ Q v) : cnt P = cnt Q := by
  unfold cnt
  apply cntN_congr
  intro i hi
  unfold bp
  simp only [hi, dif_pos]
  have := h ⟨i, hi⟩
  by_cases hp : P ⟨i, hi⟩
  · have hq := this.mp hp; simp [hp, hq]
  · have hq : ¬ Q ⟨i, hi⟩ := fun hq => hp (this.mpr hq)
    simp [hp, hq]

theorem cnt_mono {n : Nat} (P Q : Pos n → Prop) (h : ∀ v, P v → Q v) : cnt P ≤ cnt Q := by
  unfold cnt
  apply cntN_mono
  intro i hi
  unfold bp
  simp only [hi, dif_pos, decide_eq_true_eq]
  exact h _

theorem cnt_split {n : Nat} (P Q : Pos n → Prop) :
    cnt P = cnt (fun v => P v ∧ Q v) + cnt (fun v => P v ∧ ¬ Q v) := by
  unfold cnt
  rw [cntN_split (bp P) (bp Q)]
  congr 1
  · apply cntN_congr; intro i hi; unfold bp; simp only [hi, dif_pos]
    by_cases hp : P ⟨i, hi⟩ <;> by_cases hq : Q ⟨i, hi⟩ <;> simp [hp, hq]
  · apply cntN_congr; intro i hi; unfold bp; simp only [hi, dif_pos]
    by_cases hp : P ⟨i, hi⟩ <;> by_cases hq : Q ⟨i, hi⟩ <;> simp [hp, hq]

theorem cnt_true {n : Nat} : cnt (fun (_ : Pos n) => True) = n + 1 := by
  unfold cnt
  rw [cntN_congr (bp fun (_ : Pos n) => True) (fun _ => true) (n+1)]
  · exact cntN_true _
  · intro i hi; unfold bp; simp [hi]

theorem cnt_false {n : Nat} : cnt (fun (_ : Pos n) => False) = 0 := by
  unfold cnt
  rw [cntN_congr (bp fun (_ : Pos n) => False) (fun _ => false) (n+1)]
  · exact cntN_false _
  · intro i hi; unfold bp; simp [hi]

theorem cnt_eq_one {n : Nat} (v0 : Pos n) : cnt (fun v => v = v0) = 1 := by
  unfold cnt
  rw [cntN_congr (bp fun v => v = v0) (fun i => decide (i = v0.val)) (n+1)]
  · rw [cntN_single]; simp [v0.isLt]
  · intro i hi; unfold bp; simp only [hi, dif_pos]
    by_cases h : i = v0.val
    · have : (⟨i, hi⟩ : Pos n) = v0 := Fin.ext h
      simp [h, this]
    · have : (⟨i, hi⟩ : Pos n) ≠ v0 := fun e => h (congrArg Fin.val e)
      simp [h, this]

theorem cnt_pos {n : Nat} {P : Pos n → Prop} (h : 0 < cnt P) : ∃ v, P v := by
  refine Classical.byContradiction fun hn => ?_
  have : cnt P = cnt (fun (_ : Pos n) => False) :=
    cnt_congr _ _ (fun v => ⟨fun hp => hn ⟨v, hp⟩, fun f => f.elim⟩)
  rw [this, cnt_false] at h
  omega

/-- injection principle: `m` pairwise-distinct positions satisfying `P` give `m ≤ cnt P` -/
theorem cnt_inj {n : Nat} : ∀ (m : Nat) (P : Pos n → Prop) (g : Nat → Pos n),
    (∀ r, r < m → P (g r)) → (∀ r r', r < m → r' < m → g r = g r' → r = r') → m ≤ cnt P := by
  intro m
  induction m with
  | zero => intros; exact Nat.zero_le _
  | succ m ih =>
    intro P g hP hinj
    have hs := cnt_split P (fun v => v = g m)
    have h1 : cnt (fun v => P v ∧ v = g m) = 1 := by
      rw [cnt_congr _ (fun v => v = g m)]
      · exact cnt_eq_one _
      · intro v; constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨hP m (by omega), rfl⟩
    have h2 : m ≤ cnt (fun v => P v ∧ ¬ v = g m) := by
      apply ih _ g
      · intro r hr
        refine ⟨hP r (by omega), fun e => ?_⟩
        have := hinj r m (by omega) (by omega) e
        omega
      · intro r r' hr hr' e; exact hinj r r' (by omega) (by omega) e
    omega

theorem cnt_two {n : Nat} {P : Pos n → Prop} {w1 w2 : Pos n} (hne : w1 ≠ w2) (h1 : P w1) (h2 : P w2) :
    2 ≤ cnt P := by
  apply cnt_inj 2 P (fun r => if r = 0 then w1 else w2)
  · intro r hr; by_cases h : r = 0 <;> simp [h, h1, h2]
  · intro r r' hr hr' e
    by_cases a : r = 0 <;> by_cases b : r' = 0 <;> simp [a, b] at e
    · omega
    · exact absurd e hne
    · exact absurd e.symm hne
    · omega

/-- size of a cyclic interval `{v | off lo v < m}` -/
theorem cnt_arc {n : Nat} (lo : Pos n) (m : Nat) (hm : m ≤ n + 1) :
    cnt (fun v => off lo v < m) = m := by
  have hge : m ≤ cnt (fun v => off lo v < m) := by
    apply cnt_inj m _ (fun r => if h : r < n + 1 then posAt lo r h else lo)
    · intro r hr; simp only [show r < n + 1 by omega, dif_pos]; rw [off_posAt]; exact hr
    · intro r r' hr hr' e
      simp only [show r < n + 1 by omega, show r' < n + 1 by omega, dif_pos] at e
      have := congrArg (off lo) e
      rwa [off_posAt, off_posAt] at this
  have hc : n + 1 - m ≤ cnt (fun v => ¬ off lo v < m) := by
    apply cnt_inj (n + 1 - m) _ (fun r => if h : m + r < n + 1 then posAt lo (m + r) h else lo)
    · intro r hr; simp only [show m + r < n + 1 by omega, dif_pos]; rw [off_posAt]; omega
    · intro r r' hr hr' e
      simp only [show m + r < n + 1 by omega, show m + r' < n + 1 by omega, dif_pos] at e
      have := congrArg (off lo) e
      rw [off_posAt, off_posAt] at this; omega
  have hs := cnt_split (fun (_ : Pos n) => True) (fun v => off lo v < m)
  rw [cnt_true] at hs
  have e1 : cnt (fun v => True ∧ off lo v < m) = cnt (fun v => off lo v < m) :=
    cnt_congr _ _ (fun v => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  have e2 : cnt (fun v => True ∧ ¬ off lo v < m) = cnt (fun v => ¬ off lo v < m) :=
    cnt_congr _ _ (fun v => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  omega

/-- every position is reached from `v` by `nxt`-steps (offset induction helpers) -/
theorem all_of_prv_closed {n : Nat} (S : Pos n → Prop) (v : Pos n) (hv : S v)
    (hc : ∀ u, S u → S (prv u)) : ∀ u, S u := by
  -- induction on the number of nxt-steps from u to v
  have key : ∀ r, ∀ u, off u v = r → S u := by
    intro r
    induction r with
    | zero => intro u h; rw [off_eq_zero] at h; subst h; exact hv
    | succ r ih =>
      intro u h
      have h2 : off (nxt u) v = r := by rw [off_nxt_lo, h]; simp
      have := hc _ (ih _ h2)
      rwa [prv_nxt] at this
  exact fun u => key _ u rfl

theorem all_of_nxt_closed {n : Nat} (S : Pos n → Prop) (v : Pos n) (hv : S v)
    (hc : ∀ u, S u → S (nxt u)) : ∀ u, S u := by
  have key : ∀ r, ∀ u, off v u = r → S u := by
    intro r
    induction r with
    | zero => intro u h; rw [off_eq_zero] at h; subst h; exact hv
    | succ r ih =>
      intro u h
      have h2 : off v (prv u) = r := by rw [off_prv, h]; simp
      have := hc _ (ih _ h2)
      rwa [nxt_prv] at this
  exact fun u => key _ u rfl

end HSC
