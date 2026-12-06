module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Computability.Reduce
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace Mathoverflow371102

/-- Syntactic codes for partial functions `Nat ->. Nat` computable with an oracle `x : Nat -> Bool`,
extending Kleene partial recursive codes by the single-bit query primitive `oracle`. -/
inductive OracleCode : Type
  | zero : OracleCode
  | succ : OracleCode
  | left : OracleCode
  | right : OracleCode
  | oracle : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | rfind' : OracleCode → OracleCode

/-- Partial-function semantics of an `OracleCode` relative to an oracle `x : Nat -> Bool`. -/
def evalOracle (x : ℕ → Bool) : OracleCode → ℕ →. ℕ
  | .zero => pure 0
  | .succ => fun n => Part.some n.succ
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle => fun n => Part.some (cond (x n) 1 0)
  | .pair cf cg => fun n => Nat.pair <$> evalOracle x cf n <*> evalOracle x cg n
  | .comp cf cg => fun n => evalOracle x cg n >>= evalOracle x cf
  | .prec cf cg =>
      Nat.unpaired fun a n =>
        n.rec (evalOracle x cf a) fun y ih =>
          ih >>= fun i => evalOracle x cg (Nat.pair a (Nat.pair y i))
  | .rfind' cf =>
      Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun z => Nat.beq z 0) <$> evalOracle x cf (Nat.pair a (n + m))).map
          (· + m)

/-- Bijective Godel encoding of oracle codes into the natural numbers. -/
def encodeOracle : OracleCode → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .oracle => 4
  | .pair cf cg => 4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 5
  | .comp cf cg => 4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 6
  | .prec cf cg => 4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 7
  | .rfind' cf => 4 * encodeOracle cf + 8

/-- Fuel-bounded auxiliary recursion for the bijective Godel decoder `decodeOracle`. -/
def decodeOracleAux : ℕ → ℕ → OracleCode
  | 0, _ => .zero
  | _ + 1, 0 => .zero
  | _ + 1, 1 => .succ
  | _ + 1, 2 => .left
  | _ + 1, 3 => .right
  | _ + 1, 4 => .oracle
  | fuel + 1, k + 5 =>
      let q := k / 4
      let r := k % 4
      if Nat.beq r 0 then
        .pair (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else if Nat.beq r 1 then
        .comp (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else if Nat.beq r 2 then
        .prec (decodeOracleAux fuel q.unpair.1) (decodeOracleAux fuel q.unpair.2)
      else .rfind' (decodeOracleAux fuel q)

/-- Bijective Godel decoding from natural numbers to oracle codes. -/
def decodeOracle (e : ℕ) : OracleCode :=
  decodeOracleAux (e + 1) e

/-- The length-`k` prefix `[x 0, ..., x (k - 1)]` of a point `x : Nat -> Bool` in Cantor space. -/
def boolPrefix (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => boolPrefix x k ++ [x k]

/-- Bounded `k`-step evaluation of an `OracleCode` inspecting only a finite oracle prefix. -/
def evalOracleN : ℕ → List Bool → OracleCode → ℕ → Option ℕ
  | 0, _, _, _ => Option.none
  | k + 1, pref, c, n =>
      if Nat.blt n (k + 1) then
        OracleCode.casesOn c
          (Option.some 0)
          (Option.some n.succ)
          (Option.some n.unpair.1)
          (Option.some n.unpair.2)
          ((pref[n]?).map fun b => cond b 1 0)
          (fun cf cg =>
            (evalOracleN k pref cf n).bind fun a =>
              (evalOracleN k pref cg n).map fun b => Nat.pair a b)
          (fun cf cg =>
            (evalOracleN k pref cg n).bind fun a => evalOracleN k pref cf a)
          (fun cf cg =>
            n.unpair.2.casesOn (evalOracleN k pref cf n.unpair.1) fun y =>
              (evalOracleN k pref (.prec cf cg) (Nat.pair n.unpair.1 y)).bind fun i =>
                evalOracleN k pref cg (Nat.pair n.unpair.1 (Nat.pair y i)))
          (fun cf =>
            (evalOracleN k pref cf (Nat.pair n.unpair.1 n.unpair.2)).bind fun z =>
              if Nat.beq z 0 then Option.some n.unpair.2
              else evalOracleN k pref (.rfind' cf) (Nat.pair n.unpair.1 (n.unpair.2 + 1)))
      else Option.none

/-- An oracle machine `c` reaches stage `t` on oracle `x` if every earlier stage terminates with
a continuation value in `{0, 1, 2}` (`0` = silent, `1` = emit `false`, `2` = emit `true`). -/
def OracleStepAlive (c : OracleCode) (x : ℕ → Bool) (t : ℕ) : Prop :=
  ∀ s < t, ∃ v ∈ evalOracle x c s, v < 3

/-- An oracle machine `c` emits bit `b` at stage `t` on oracle `x` if it reaches stage `t` and
outputs `1` (for `false`) or `2` (for `true`) at stage `t`. -/
def OracleEmitsAt (c : OracleCode) (x : ℕ → Bool) (t : ℕ) (b : Bool) : Prop :=
  OracleStepAlive c x t ∧ cond b 2 1 ∈ evalOracle x c t

/-- Inductive specification that stage `t` is the `n`-th bit-emitting stage of `c` on `x`. -/
def IsNthEmission (c : OracleCode) (x : ℕ → Bool) : ℕ → ℕ → Prop
  | 0, t => (∃ b, OracleEmitsAt c x t b) ∧ ∀ s < t, ¬∃ b, OracleEmitsAt c x s b
  | n + 1, t =>
      (∃ b, OracleEmitsAt c x t b) ∧
        ∃ u < t, IsNthEmission c x n u ∧ ∀ s, u < s → s < t → ¬∃ b, OracleEmitsAt c x s b

/-- An oracle code `c` defines the total map `f : (Nat -> Bool) -> (Nat -> Bool)` if on every `x`
the emitted bit stream is infinite and its `n`-th bit equals `f x n`. -/
def DefinesCantorMap (c : OracleCode) (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → Bool) (n : ℕ), ∃ t : ℕ, IsNthEmission c x n t ∧ OracleEmitsAt c x t (f x n)

/-- An oracle code `c` defines the Cantor homeomorphism `f : (Nat -> Bool) ~_t (Nat -> Bool)`. -/
def DefinesCantorHomeo (c : OracleCode) (f : (ℕ → Bool) ≃ₜ (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → Bool) (n : ℕ), ∃ t : ℕ, IsNthEmission c x n t ∧ OracleEmitsAt c x t (f x n)

/-- Direct Type-2 bit-oracle representation: `c` outputs `cond (f x n) 1 0` directly at `n`. -/
def DirectDefinesCantorMap (c : OracleCode) (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → Bool) (n : ℕ), cond (f x n) 1 0 ∈ evalOracle x c n

/-- Two homeomorphisms of Cantor space are topologically conjugate if a homeomorphism intertwines
their actions. -/
def AreTopologicallyConjugate (f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) : Prop :=
  ∃ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ x : ℕ → Bool, φ (f₁ x) = f₂ (φ x)

/-- Two homeomorphisms of Cantor space are flip conjugate if the first is topologically conjugate
either to the second or to its inverse. -/
def AreFlipConjugate (f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) : Prop :=
  AreTopologicallyConjugate f₁ f₂ ∨ AreTopologicallyConjugate f₁ f₂.symm

/-- Index set of Godel-coded pairs of oracle machines defining topologically conjugate
homeomorphisms of `X = {0, 1}^Nat`. -/
def EffectiveCantorIso (p : ℕ) : Prop :=
  ∃ f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
    DefinesCantorHomeo (decodeOracle p.unpair.1) f₁ ∧
      DefinesCantorHomeo (decodeOracle p.unpair.2) f₂ ∧
      AreTopologicallyConjugate f₁ f₂

/-- Index set of Godel-coded pairs of oracle machines defining flip-conjugate homeomorphisms of
`X = {0, 1}^Nat`. -/
def EffectiveCantorFlipIso (p : ℕ) : Prop :=
  ∃ f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
    DefinesCantorHomeo (decodeOracle p.unpair.1) f₁ ∧
      DefinesCantorHomeo (decodeOracle p.unpair.2) f₂ ∧
      AreFlipConjugate f₁ f₂

/-- Index set of Godel-coded pairs in the direct Type-2 bit-oracle model defining topologically
conjugate homeomorphisms of `X = {0, 1}^Nat`. -/
def DirectEffectiveCantorIso (p : ℕ) : Prop :=
  ∃ f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
    DirectDefinesCantorMap (decodeOracle p.unpair.1) f₁ ∧
      DirectDefinesCantorMap (decodeOracle p.unpair.2) f₂ ∧
      AreTopologicallyConjugate f₁ f₂

/-- Index set of Godel numbers of oracle machines defining total maps `X -> X`. -/
def EffectiveCantorTotal (e : ℕ) : Prop :=
  ∃ f : (ℕ → Bool) → (ℕ → Bool), DefinesCantorMap (decodeOracle e) f

/-- Index set of Godel numbers of oracle machines defining injective total maps `X -> X`. -/
def EffectiveCantorInjective (e : ℕ) : Prop :=
  ∃ f : (ℕ → Bool) → (ℕ → Bool), DefinesCantorMap (decodeOracle e) f ∧ Function.Injective f

/-- Index set of Godel numbers of oracle machines defining surjective total maps `X -> X`. -/
def EffectiveCantorSurjective (e : ℕ) : Prop :=
  ∃ f : (ℕ → Bool) → (ℕ → Bool), DefinesCantorMap (decodeOracle e) f ∧ Function.Surjective f

/-- Index set of Godel numbers of oracle machines defining homeomorphisms of `X = {0, 1}^Nat`. -/
def EffectiveCantorHomeo (e : ℕ) : Prop :=
  ∃ f : (ℕ → Bool) ≃ₜ (ℕ → Bool), DefinesCantorHomeo (decodeOracle e) f

/-- Index set of Godel-coded pairs of oracle machines defining Cantor homeomorphisms that are
conjugate via a computable Cantor homeomorphism. -/
def EffectiveCantorComputableIso (p : ℕ) : Prop :=
  ∃ f₁ f₂ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
    DefinesCantorHomeo (decodeOracle p.unpair.1) f₁ ∧
      DefinesCantorHomeo (decodeOracle p.unpair.2) f₂ ∧
      (∃ e : ℕ, DefinesCantorHomeo (decodeOracle e) φ) ∧
      ∀ x : ℕ → Bool, φ (f₁ x) = f₂ (φ x)

private lemma naBET (a b : ℕ) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma naBET1 (a b : ℕ) : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq
private lemma deOAS :
 ∀ {e f₁ f₂ : ℕ}, e < f₁ → e < f₂ → decodeOracleAux f₁ e = decodeOracleAux f₂ e
 | 0, _ + 1, _ + 1, _, _ => rfl
 | 1, _ + 1, _ + 1, _, _ => rfl
 | 2, _ + 1, _ + 1, _, _ => rfl
 | 3, _ + 1, _ + 1, _, _ => rfl
 | 4, _ + 1, _ + 1, _, _ => rfl
 | k + 5, f₁ + 1, f₂ + 1, h₁, h₂ => by
  have hq : k / 4 ≤ k := Nat.div_le_self k 4
  have hq1 : (k / 4).unpair.1 ≤ k / 4 := Nat.unpair_left_le (k / 4)
  have hq2 : (k / 4).unpair.2 ≤ k / 4 := Nat.unpair_right_le (k / 4)
  have i1 := deOAS (e := (k / 4).unpair.1) (f₁ := f₁) (f₂ := f₂) (by omega) (by omega)
  have i2 := deOAS (e := (k / 4).unpair.2) (f₁ := f₁) (f₂ := f₂) (by omega) (by omega)
  have iq := deOAS (e := k / 4) (f₁ := f₁) (f₂ := f₂) (by omega) (by omega)
  simp only [decodeOracleAux, i1, i2, iq]
private lemma deOS (k : ℕ) : decodeOracle (k + 5) =
  let q := k / 4
  let r := k % 4
  if Nat.beq r 0 then .pair (decodeOracle q.unpair.1) (decodeOracle q.unpair.2)
  else if Nat.beq r 1 then .comp (decodeOracle q.unpair.1) (decodeOracle q.unpair.2)
  else if Nat.beq r 2 then .prec (decodeOracle q.unpair.1) (decodeOracle q.unpair.2)
  else .rfind' (decodeOracle q) := by
 have hq : k / 4 ≤ k := Nat.div_le_self k 4
 have hq1 : (k / 4).unpair.1 ≤ k / 4 := Nat.unpair_left_le (k / 4)
 have hq2 : (k / 4).unpair.2 ≤ k / 4 := Nat.unpair_right_le (k / 4)
 have e1 : decodeOracleAux (k + 5) (k / 4).unpair.1 = decodeOracle (k / 4).unpair.1 :=
  deOAS (by omega) (by omega)
 have e2 : decodeOracleAux (k + 5) (k / 4).unpair.2 = decodeOracle (k / 4).unpair.2 :=
  deOAS (by omega) (by omega)
 have eq0 : decodeOracleAux (k + 5) (k / 4) = decodeOracle (k / 4) := deOAS (by omega) (by omega)
 change decodeOracleAux (k + 6) (k + 5) = _; simp only [decodeOracleAux, e1, e2, eq0]

/-- The Godel encoding `encodeOracle` and decoding `decodeOracle` form an exact bijection between
`OracleCode` and `Nat`. -/
theorem decodeOracle_encodeOracle_bijection :
    (∀ c : OracleCode, decodeOracle (encodeOracle c) = c) ∧
      (∀ e : ℕ, encodeOracle (decodeOracle e) = e) := by
 refine ⟨?_, ?_⟩
 · intro c
   induction c with
   | zero => rfl
   | succ => rfl
   | left => rfl
   | right => rfl
   | oracle => rfl
   | pair cf cg ihf ihg =>
    rw [encodeOracle, deOS]
    have hr : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg)) % 4 = 0 := by omega
    have hq : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg)) / 4 =
     Nat.pair (encodeOracle cf) (encodeOracle cg) := by omega
    simp [hr, hq, ihf, ihg]
   | comp cf cg ihf ihg =>
    have hrew : encodeOracle (.comp cf cg) =
     (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 1) + 5 := by
     simp only [encodeOracle]
    rw [hrew, deOS]
    have hr : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 1) % 4 = 1 := by omega
    have hq : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 1) / 4 =
     Nat.pair (encodeOracle cf) (encodeOracle cg) := by omega
    simp [hr, hq, ihf, ihg]
   | prec cf cg ihf ihg =>
    have hrew : encodeOracle (.prec cf cg) =
     (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 2) + 5 := by
     simp only [encodeOracle]
    rw [hrew, deOS]
    have hr : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 2) % 4 = 2 := by omega
    have hq : (4 * Nat.pair (encodeOracle cf) (encodeOracle cg) + 2) / 4 =
     Nat.pair (encodeOracle cf) (encodeOracle cg) := by omega
    simp [hr, hq, ihf, ihg]
   | rfind' cf ihf =>
    have hrew : encodeOracle (.rfind' cf) = (4 * encodeOracle cf + 3) + 5 := by
     simp only [encodeOracle]
    rw [hrew, deOS]
    have hr : (4 * encodeOracle cf + 3) % 4 = 3 := by omega
    have hq : (4 * encodeOracle cf + 3) / 4 = encodeOracle cf := by omega
    simp [hr, hq, ihf]
 · intro e
   induction e using Nat.strong_induction_on with
   | h e ih =>
    match e with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 =>
     rw [deOS]
     have hq : k / 4 ≤ k := Nat.div_le_self k 4
     have hq1 : (k / 4).unpair.1 ≤ k / 4 := Nat.unpair_left_le (k / 4)
     have hq2 : (k / 4).unpair.2 ≤ k / 4 := Nat.unpair_right_le (k / 4)
     have ih1 := ih (k / 4).unpair.1 (by omega)
     have ih2 := ih (k / 4).unpair.2 (by omega)
     have ihq := ih (k / 4) (by omega)
     have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
     rcases hrem with h0 | h1 | h2 | h3
     · simp only [h0, Nat.beq, ↓reduceIte, encodeOracle, ih1, ih2, Nat.pair_unpair]; omega
     · simp only [h1, Nat.beq, Bool.false_eq_true, ↓reduceIte, encodeOracle, ih1, ih2,
        Nat.pair_unpair]; omega
     · simp only [h2, Nat.beq, Bool.false_eq_true, ↓reduceIte, encodeOracle, ih1, ih2,
        Nat.pair_unpair]; omega
     · simp only [h3, Nat.beq, Bool.false_eq_true, ↓reduceIte, encodeOracle, ihq]; omega

private lemma enOI : Function.Injective encodeOracle := fun c₁ c₂ h => by
 have := congrArg decodeOracle h
 rwa [decodeOracle_encodeOracle_bijection.1, decodeOracle_encodeOracle_bijection.1] at this
private lemma boPL (x : ℕ → Bool) (k : ℕ) : (boolPrefix x k).length = k := by
 induction k with
 | zero => rfl
 | succ k ih => simp [boolPrefix, ih]
private lemma boPGE? (x : ℕ → Bool) {k n : ℕ} (hn : n < k) :
 (boolPrefix x k)[n]? = some (x n) := by
 induction k with
 | zero => omega
 | succ k ih =>
  simp only [boolPrefix]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
  · rw [List.getElem?_append_left (by rw [boPL]; exact hlt)]
    exact ih hlt
  · rw [List.getElem?_append_right (by rw [boPL])]
    simp [boPL]
private lemma boPP (x : ℕ → Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
 boolPrefix x k₁ <+: boolPrefix x k₂ := by
 induction hk with
 | refl => exact List.prefix_rfl
 | @step m _ ih => exact ih.trans (List.prefix_append _ _)
private lemma boPEO {x y : ℕ → Bool} {k : ℕ} (h : ∀ i < k, x i = y i) :
 boolPrefix x k = boolPrefix y k := by
 induction k with
 | zero => rfl
 | succ k ih =>
  simp only [boolPrefix, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
private lemma evONB {k : ℕ} {pref : List Bool} {c : OracleCode} {n v : ℕ}
 (h : evalOracleN k pref c n = some v) : n < k := by
 cases k with
 | zero => simp [evalOracleN] at h
 | succ k =>
  unfold evalOracleN at h
  cases hlt : Nat.blt n (k + 1)
  · simp [hlt] at h
  · exact (naBET1 n (k + 1)).mp hlt
private lemma evONM : ∀ {k₁ k₂ : ℕ} {p₁ p₂ : List Bool} {c : OracleCode} {n v : ℕ},
  k₁ ≤ k₂ → p₁ <+: p₂ → evalOracleN k₁ p₁ c n = some v →
  evalOracleN k₂ p₂ c n = some v
 | 0, _, _, _, _, _, _, _, _, h => by simp [evalOracleN] at h
 | k₁ + 1, k₂ + 1, p₁, p₂, c, n, v, hk, hp, h => by
  have hk' : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hk
  have hn1 : n < k₁ + 1 := evONB h
  have hn2 : n < k₂ + 1 := Nat.lt_of_lt_of_le hn1 hk
  have hb1 : Nat.blt n (k₁ + 1) = true := (naBET1 _ _).mpr hn1
  have hb2 : Nat.blt n (k₂ + 1) = true := (naBET1 _ _).mpr hn2
  cases c with
  | zero => simpa [evalOracleN, hb1, hb2] using h
  | succ => simpa [evalOracleN, hb1, hb2] using h
  | left => simpa [evalOracleN, hb1, hb2] using h
  | right => simpa [evalOracleN, hb1, hb2] using h
  | oracle =>
   simp only [evalOracleN, hb1, hb2, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
   rcases h with ⟨b, hb, hv⟩
   refine ⟨b, ?_, hv⟩
   rcases hp with ⟨_, rfl⟩
   rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
  | pair cf cg =>
   simp only [evalOracleN, hb1, hb2, ↓reduceIte, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at h ⊢
   rcases h with ⟨a, ha, b, hb, hv⟩
   exact ⟨a, evONM hk' hp ha, b, evONM hk' hp hb, hv⟩
  | comp cf cg =>
   simp only [evalOracleN, hb1, hb2, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
   rcases h with ⟨a, ha, hf⟩
   exact ⟨a, evONM hk' hp ha, evONM hk' hp hf⟩
  | prec cf cg =>
   simp only [evalOracleN, hb1, hb2, ↓reduceIte] at h ⊢
   cases hy : n.unpair.2 with
   | zero =>
    simp only [hy] at h ⊢; exact evONM hk' hp h
   | succ y =>
    simp only [hy, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨i, hi, hg⟩
    exact ⟨i, evONM hk' hp hi, evONM hk' hp hg⟩
  | rfind' cf =>
   simp only [evalOracleN, hb1, hb2, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
   rcases h with ⟨z, hz, hr⟩
   refine ⟨z, evONM hk' hp hz, ?_⟩
   cases hzb : Nat.beq z 0
   · simp only [hzb, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact evONM hk' hp hr
   · simpa [hzb] using hr
private lemma liFC {α β : Type*} {f g : α → β → α} {l : List β}
 (h : ∀ a, ∀ b ∈ l, f a b = g a b) (init : α) :
 l.foldl f init = l.foldl g init := by
 induction l generalizing init with
 | nil => rfl
 | cons b bs ih =>
  simp only [List.foldl_cons, h init b List.mem_cons_self]
  exact (ih fun a c hc => h a c (List.mem_cons_of_mem b hc)) _
private lemma paBD {α β : Type} (o : Part α) (f : α → Part β) : o >>= f = Part.bind o f := rfl
private lemma pfMB {o : Part ℕ} {f : ℕ →. ℕ} {v : ℕ} :
    v ∈ (o >>= f) ↔ ∃ a ∈ o, v ∈ f a := Part.mem_bind_iff
private lemma pfSB (a : ℕ) (f : ℕ →. ℕ) : Part.some a >>= f = f a := Part.bind_some a f
private lemma pfPA {α β : Type*} (b : β) (a : α) : (pure b : α →. β) a = Part.some b := rfl
private lemma evONS : ∀ {k : ℕ} {x : ℕ → Bool} {c : OracleCode} {n v : ℕ},
  evalOracleN k (boolPrefix x k) c n = some v → v ∈ evalOracle x c n
 | 0, _, _, _, _, h => by simp [evalOracleN] at h
 | k + 1, x, c, n, v, h => by
  have hn : n < k + 1 := evONB h
  have hb : Nat.blt n (k + 1) = true := (naBET1 _ _).mpr hn
  have hsub : ∀ {c' n' v'}, evalOracleN k (boolPrefix x (k + 1)) c' n' = some v' →
   v' ∈ evalOracle x c' n' := by
   intro c' n' v' hs
   have hn' : n' < k := evONB hs
   suffices heq : ∀ {j c'' m}, j ≤ k →
    evalOracleN j (boolPrefix x (k + 1)) c'' m = evalOracleN j (boolPrefix x k) c'' m by
    rw [heq le_rfl] at hs; exact evONS hs
   intro j
   induction j with
   | zero => intros; rfl
   | succ j ihj =>
    intro c'' m hj
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    cases hmb : Nat.blt m (j + 1)
    · simp [evalOracleN, hmb]
    · have hm : m < j + 1 := (naBET1 _ _).mp hmb
      cases c'' <;> simp only [evalOracleN, hmb, ↓reduceIte]
      · rw [boPGE? x (Nat.lt_of_lt_of_le hm (Nat.le_succ_of_le hj)),
         boPGE? x (Nat.lt_of_lt_of_le hm hj)]
      · simp only [ihj hjk]
      · simp only [ihj hjk]
      · cases m.unpair.2 <;> simp only [ihj hjk]
      · simp only [ihj hjk]
  cases c with
  | zero =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact Part.mem_some 0
  | succ =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact Part.mem_some _
  | left =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact Part.mem_some _
  | right =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.some.injEq] at h; subst h; exact Part.mem_some _
  | oracle =>
   simp only [evalOracleN, hb, ↓reduceIte, boPGE? x hn, Option.map_some, Option.some.injEq] at h
   subst h; exact Part.mem_some _
  | pair cf cg =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
   rcases h with ⟨a, ha, b, hbg, rfl⟩
   simp only [evalOracle, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.map_eq_map,
    Part.mem_map_iff]
   exact ⟨_, ⟨a, hsub ha, rfl⟩, b, hsub hbg, rfl⟩
  | comp cf cg =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.bind_eq_some_iff] at h
   rcases h with ⟨a, ha, hf⟩
   exact Part.mem_bind_iff.mpr ⟨a, hsub ha, hsub hf⟩
  | prec cf cg =>
   simp only [evalOracleN, hb, ↓reduceIte] at h; simp only [evalOracle, Nat.unpaired]
   cases hy : n.unpair.2 with
   | zero =>
    simp only [hy] at h ⊢; exact hsub h
   | succ y =>
    simp only [hy, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨i, hi, hg⟩
    simp only [paBD, Part.mem_bind_iff]
    refine ⟨i, ?_, hsub hg⟩
    have hrec := hsub hi
    simpa [evalOracle, Nat.unpaired] using hrec
  | rfind' cf =>
   simp only [evalOracleN, hb, ↓reduceIte, Option.bind_eq_some_iff] at h
   rcases h with ⟨z, hz, hr⟩
   have hzf := hsub hz
   simp only [evalOracle, Nat.unpaired, Part.map_eq_map, Part.mem_map_iff]
   cases hzb : Nat.beq z 0
   · simp only [hzb, Bool.false_eq_true, ↓reduceIte] at hr
     have hrec := hsub hr
     simp only [evalOracle, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map,
      Part.mem_map_iff] at hrec
     rcases hrec with ⟨d, hdmem, rfl⟩
     rcases Nat.mem_rfind.mp hdmem with ⟨hd0, hdmin⟩
     refine ⟨d + 1, Nat.mem_rfind.mpr ⟨?_, ?_⟩, by omega⟩
     · have heq : d + 1 + n.unpair.2 = d + (n.unpair.2 + 1) := by omega
       rwa [heq]
     · intro j hj
       cases j with
       | zero =>
        rw [zero_add, Part.mem_map_iff]; exact ⟨z, hzf, hzb⟩
       | succ j =>
        have := hdmin (Nat.lt_of_succ_lt_succ hj)
        have heq : j + 1 + n.unpair.2 = j + (n.unpair.2 + 1) := by omega
        rwa [heq]
   · simp only [hzb, ↓reduceIte, Option.some.injEq] at hr; subst hr
     refine ⟨0, Nat.mem_rfind.mpr ⟨?_, fun {j} hj => absurd hj (Nat.not_lt_zero j)⟩, zero_add _⟩
     rw [zero_add, Part.mem_map_iff]; exact ⟨z, hzf, hzb⟩
private lemma evONP : ∀ {k : ℕ} {p₁ p₂ : List Bool} {c : OracleCode} {n : ℕ},
  (∀ i < k, p₁[i]? = p₂[i]?) → evalOracleN k p₁ c n = evalOracleN k p₂ c n
 | 0, _, _, _, _, _ => rfl
 | k + 1, p₁, p₂, c, n, hp => by
  have hp' : ∀ i < k, p₁[i]? = p₂[i]? := fun i hi => hp i (Nat.lt_succ_of_lt hi)
  cases hnb : Nat.blt n (k + 1)
  · simp [evalOracleN, hnb]
  · have hn : n < k + 1 := (naBET1 _ _).mp hnb
    cases c <;> simp only [evalOracleN, hnb, ↓reduceIte]
    · rw [hp n hn]
    · simp only [evONP hp']
    · simp only [evONP hp']
    · cases n.unpair.2 <;> simp only [evONP hp']
    · simp only [evONP hp']
private lemma evONL (x : ℕ → Bool) {k₁ k₂ : ℕ} {c : OracleCode} {n v : ℕ}
 (hk : k₁ ≤ k₂) (h : evalOracleN k₁ (boolPrefix x k₁) c n = some v) :
 evalOracleN k₂ (boolPrefix x k₂) c n = some v :=
 evONM hk (boPP x hk) h

/-- Exact bounded-fuel and finite-use characterization of `evalOracle`: `v in evalOracle x c n`
holds if and only if `evalOracleN k (boolPrefix x k) c n = some v` for some fuel `k`. -/
theorem mem_evalOracle_iff_evalOracleN (x : ℕ → Bool) (c : OracleCode) (n v : ℕ) :
    v ∈ evalOracle x c n ↔ ∃ k : ℕ, evalOracleN k (boolPrefix x k) c n = Option.some v := by
 refine ⟨?_, fun ⟨k, hk⟩ => evONS hk⟩
 induction c generalizing n v with
 | zero =>
  intro hv; simp only [evalOracle, pure, PFun.pure, Part.mem_some_iff] at hv; subst hv
  refine ⟨n + 1, ?_⟩
  simp [evalOracleN, (naBET1 n (n + 1)).mpr (Nat.lt_succ_self n)]
 | succ =>
  intro hv; simp only [evalOracle, Part.mem_some_iff] at hv; subst hv
  refine ⟨n + 1, ?_⟩
  simp [evalOracleN, (naBET1 n (n + 1)).mpr (Nat.lt_succ_self n)]
 | left =>
  intro hv; simp only [evalOracle, Part.mem_some_iff] at hv; subst hv
  refine ⟨n + 1, ?_⟩
  simp [evalOracleN, (naBET1 n (n + 1)).mpr (Nat.lt_succ_self n)]
 | right =>
  intro hv; simp only [evalOracle, Part.mem_some_iff] at hv; subst hv
  refine ⟨n + 1, ?_⟩
  simp [evalOracleN, (naBET1 n (n + 1)).mpr (Nat.lt_succ_self n)]
 | oracle =>
  intro hv; simp only [evalOracle, Part.mem_some_iff] at hv; subst hv
  refine ⟨n + 1, ?_⟩
  simp [evalOracleN, (naBET1 n (n + 1)).mpr (Nat.lt_succ_self n), boPGE? x (Nat.lt_succ_self n)]
 | pair cf cg ihf ihg =>
  intro hv
  simp only [evalOracle, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.map_eq_map,
   Part.mem_map_iff] at hv
  rcases hv with ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
  rcases ihf n a ha with ⟨k₁, hk₁⟩
  rcases ihg n b hb with ⟨k₂, hk₂⟩
  let K := max n (max k₁ k₂)
  have h1 : evalOracleN K (boolPrefix x (K + 1)) cf n = some a := by
   rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
    rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
   exact evONL x (le_trans (le_max_left k₁ k₂) (le_max_right _ _)) hk₁
  have h2 : evalOracleN K (boolPrefix x (K + 1)) cg n = some b := by
   rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
    rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
   exact evONL x (le_trans (le_max_right k₁ k₂) (le_max_right _ _)) hk₂
  refine ⟨K + 1, ?_⟩
  have hnb : Nat.blt n (K + 1) = true := (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
  simp [evalOracleN, hnb, h1, h2]
 | comp cf cg ihf ihg =>
  intro hv
  rcases Part.mem_bind_iff.mp hv with ⟨a, hg, hf⟩
  rcases ihg n a hg with ⟨k₁, hk₁⟩
  rcases ihf a v hf with ⟨k₂, hk₂⟩
  let K := max n (max k₁ k₂)
  have h1 : evalOracleN K (boolPrefix x (K + 1)) cg n = some a := by
   rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
    rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
   exact evONL x (le_trans (le_max_left k₁ k₂) (le_max_right _ _)) hk₁
  have h2 : evalOracleN K (boolPrefix x (K + 1)) cf a = some v := by
   rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
    rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
   exact evONL x (le_trans (le_max_right k₁ k₂) (le_max_right _ _)) hk₂
  refine ⟨K + 1, ?_⟩
  have hnb : Nat.blt n (K + 1) = true := (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
  simp [evalOracleN, hnb, h1, h2]
 | prec cf cg ihf ihg =>
  have hpair : ∀ a m v, v ∈ evalOracle x (.prec cf cg) (Nat.pair a m) →
   ∃ k, evalOracleN k (boolPrefix x k) (.prec cf cg) (Nat.pair a m) = some v := by
   intro a m
   induction m with
   | zero =>
    intro v hv; simp only [evalOracle, Nat.unpaired, Nat.unpair_pair] at hv
    rcases ihf a v hv with ⟨k₁, hk₁⟩
    let K := max (Nat.pair a 0) k₁
    refine ⟨K + 1, ?_⟩
    have hnb : Nat.blt (Nat.pair a 0) (K + 1) = true :=
     (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
    have h1 : evalOracleN K (boolPrefix x (K + 1)) cf a = some v := by
     rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
      rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
     exact evONL x (le_max_right _ _) hk₁
    simp [evalOracleN, hnb, h1]
   | succ y ihy =>
    intro v hv
    simp only [evalOracle, Nat.unpaired, Nat.unpair_pair, paBD, Part.mem_bind_iff] at hv
    rcases hv with ⟨i, hi, hg⟩
    have hi' : i ∈ evalOracle x (.prec cf cg) (Nat.pair a y) := by
     simpa [evalOracle, Nat.unpaired] using hi
    rcases ihy i hi' with ⟨k₁, hk₁⟩
    rcases ihg (Nat.pair a (Nat.pair y i)) v hg with ⟨k₂, hk₂⟩
    let K := max (Nat.pair a (y + 1)) (max k₁ k₂)
    refine ⟨K + 1, ?_⟩
    have hnb : Nat.blt (Nat.pair a (y + 1)) (K + 1) = true :=
     (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
    have h1 : evalOracleN K (boolPrefix x (K + 1)) (.prec cf cg) (Nat.pair a y) =
     some i := by
     rw [evONP (p₂ := boolPrefix x K) (fun j hj => by
      rw [boPGE? x (Nat.lt_succ_of_lt hj), boPGE? x hj])]
     exact evONL x (le_trans (le_max_left k₁ k₂) (le_max_right _ _)) hk₁
    have h2 : evalOracleN K (boolPrefix x (K + 1)) cg (Nat.pair a (Nat.pair y i)) =
     some v := by
     rw [evONP (p₂ := boolPrefix x K) (fun j hj => by
      rw [boPGE? x (Nat.lt_succ_of_lt hj), boPGE? x hj])]
     exact evONL x (le_trans (le_max_right k₁ k₂) (le_max_right _ _)) hk₂
    simp [evalOracleN, hnb, h1, h2]
  intro hv; rw [← Nat.pair_unpair n] at hv ⊢; exact hpair n.unpair.1 n.unpair.2 v hv
 | rfind' cf ihf =>
  intro hv; simp only [evalOracle, Nat.unpaired, Part.map_eq_map, Part.mem_map_iff] at hv
  rcases hv with ⟨d, hdmem, rfl⟩
  rcases Nat.mem_rfind.mp hdmem with ⟨hd0, hdmin⟩
  simp only [← Part.map_eq_map] at hd0 hdmin
  suffices hstep : ∀ d m,
   true ∈ (fun z => Nat.beq z 0) <$> evalOracle x cf (Nat.pair n.unpair.1 (d + m)) →
   (∀ {j}, j < d →
    false ∈ (fun z => Nat.beq z 0) <$> evalOracle x cf (Nat.pair n.unpair.1 (j + m))) →
   ∃ k, evalOracleN k (boolPrefix x k) (.rfind' cf) (Nat.pair n.unpair.1 m) =
    some (d + m) by
   rcases hstep d n.unpair.2 hd0 hdmin with ⟨k, hk⟩
   rw [Nat.pair_unpair] at hk; exact ⟨k, hk⟩
  intro d
  induction d with
  | zero =>
   intro m h0 _; simp only [zero_add, Part.map_eq_map, Part.mem_map_iff] at h0
   rcases h0 with ⟨z, hz, hzb⟩
   rcases ihf _ z hz with ⟨k₁, hk₁⟩
   let K := max (Nat.pair n.unpair.1 m) k₁
   refine ⟨K + 1, ?_⟩
   have hnb : Nat.blt (Nat.pair n.unpair.1 m) (K + 1) = true :=
    (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
   have h1 : evalOracleN K (boolPrefix x (K + 1)) cf (Nat.pair n.unpair.1 m) =
    some z := by
    rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
     rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
    exact evONL x (le_max_right _ _) hk₁
   simp only [evalOracleN, hnb, ↓reduceIte, Nat.unpair_pair, h1, Option.bind_some, hzb, zero_add]
  | succ d ihd =>
   intro m h0 hmin
   have hm0 := hmin (Nat.zero_lt_succ d)
   simp only [zero_add, Part.map_eq_map, Part.mem_map_iff] at hm0
   rcases hm0 with ⟨z, hz, hzb⟩
   rcases ihf _ z hz with ⟨k₁, hk₁⟩
   have h0' : true ∈ (fun z => Nat.beq z 0) <$>
    evalOracle x cf (Nat.pair n.unpair.1 (d + (m + 1))) := by
    have heq : d + (m + 1) = d + 1 + m := by omega
    rwa [heq]
   have hmin' : ∀ {j}, j < d → false ∈ (fun z => Nat.beq z 0) <$>
    evalOracle x cf (Nat.pair n.unpair.1 (j + (m + 1))) := by
    intro j hj
    have := hmin (Nat.succ_lt_succ hj)
    have heq : j + (m + 1) = j + 1 + m := by omega
    rwa [heq]
   rcases ihd (m + 1) h0' hmin' with ⟨k₂, hk₂⟩
   let K := max (Nat.pair n.unpair.1 m) (max k₁ k₂)
   refine ⟨K + 1, ?_⟩
   have hnb : Nat.blt (Nat.pair n.unpair.1 m) (K + 1) = true :=
    (naBET1 _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _))
   have h1 : evalOracleN K (boolPrefix x (K + 1)) cf (Nat.pair n.unpair.1 m) =
    some z := by
    rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
     rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
    exact evONL x (le_trans (le_max_left k₁ k₂) (le_max_right _ _)) hk₁
   have h2 : evalOracleN K (boolPrefix x (K + 1)) (.rfind' cf)
    (Nat.pair n.unpair.1 (m + 1)) = some (d + (m + 1)) := by
    rw [evONP (p₂ := boolPrefix x K) (fun i hi => by
     rw [boPGE? x (Nat.lt_succ_of_lt hi), boPGE? x hi])]
    exact evONL x (le_trans (le_max_right k₁ k₂) (le_max_right _ _)) hk₂
   have hsum : d + (m + 1) = d + 1 + m := by omega
   rw [hsum] at h2
   simp only [evalOracleN, hnb, ↓reduceIte, Nat.unpair_pair, h1, Option.bind_some, hzb,
     Bool.false_eq_true, h2]

private def evTL (k : ℕ) (tab : List (Option ℕ)) (e n : ℕ) : Option ℕ :=
  if Nat.blt n k then (tab[e * k + n]?).join else none
private def evTC (pref : List Bool) (k : ℕ) (tab : List (Option ℕ)) (e n : ℕ) : Option ℕ :=
 match e with
 | 0 => some 0
 | 1 => some n.succ
 | 2 => some n.unpair.1
 | 3 => some n.unpair.2
 | 4 => (pref[n]?).map fun b => cond b 1 0
 | m + 5 =>
  let q := m / 4
  let r := m % 4
  if Nat.beq r 0 then
   (evTL k tab q.unpair.1 n).bind fun a =>
    (evTL k tab q.unpair.2 n).map fun b => Nat.pair a b
  else if Nat.beq r 1 then
   (evTL k tab q.unpair.2 n).bind fun a => evTL k tab q.unpair.1 a
  else if Nat.beq r 2 then
   n.unpair.2.casesOn (evTL k tab q.unpair.1 n.unpair.1) fun y =>
    (evTL k tab (m + 5) (Nat.pair n.unpair.1 y)).bind fun i =>
     evTL k tab q.unpair.2 (Nat.pair n.unpair.1 (Nat.pair y i))
  else
   (evTL k tab q (Nat.pair n.unpair.1 n.unpair.2)).bind fun z =>
    if Nat.beq z 0 then some n.unpair.2
    else evTL k tab (m + 5) (Nat.pair n.unpair.1 (n.unpair.2 + 1))
private def evT (pref : List Bool) (eMax : ℕ) : ℕ → List (Option ℕ)
 | 0 => []
 | k + 1 =>
  let prev := evT pref eMax k
  (List.range ((eMax + 1) * (k + 1))).map fun idx =>
   evTC pref k prev (idx / (k + 1)) (idx % (k + 1))
private lemma evTS (pref : List Bool) (eMax : ℕ) :
 ∀ k e n, e ≤ eMax → evTL k (evT pref eMax k) e n = evalOracleN k pref (decodeOracle e) n
 | 0, _, _, _ => by simp [evTL, evalOracleN, Nat.blt, Nat.ble]
 | k + 1, e, n, he => by
  cases hnb : Nat.blt n (k + 1)
  · simp [evTL, evalOracleN, hnb]
  · have hn : n < k + 1 := (naBET1 _ _).mp hnb
    have hidx : e * (k + 1) + n < (eMax + 1) * (k + 1) := by
     have h1 : e * (k + 1) + n < (e + 1) * (k + 1) := by rw [Nat.add_mul, one_mul]; omega
     have h2 : (e + 1) * (k + 1) ≤ (eMax + 1) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) (Nat.succ_le_succ he)
     exact Nat.lt_of_lt_of_le h1 h2
    have hdiv : (e * (k + 1) + n) / (k + 1) = e := by
     rw [Nat.mul_comm e (k + 1), Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt hn, add_zero]
    have hmod : (e * (k + 1) + n) % (k + 1) = n := by
     rw [Nat.mul_comm e (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
    simp only [evTL, hnb, ↓reduceIte, evT, List.getElem?_map,
     List.getElem?_range hidx, Option.map_some, Option.join_some, hdiv, hmod]
    match e with
    | 0 => simp [evTC, decodeOracle, decodeOracleAux, evalOracleN, hnb]
    | 1 => simp [evTC, decodeOracle, decodeOracleAux, evalOracleN, hnb]
    | 2 => simp [evTC, decodeOracle, decodeOracleAux, evalOracleN, hnb]
    | 3 => simp [evTC, decodeOracle, decodeOracleAux, evalOracleN, hnb]
    | 4 => simp [evTC, decodeOracle, decodeOracleAux, evalOracleN, hnb]
    | m + 5 =>
     have hq : m / 4 ≤ eMax := le_trans (Nat.div_le_self m 4) (by omega)
     have hq1 : (m / 4).unpair.1 ≤ eMax := le_trans (Nat.unpair_left_le _) hq
     have hq2 : (m / 4).unpair.2 ≤ eMax := le_trans (Nat.unpair_right_le _) hq
     have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
     simp only [evTC, deOS]
     rcases hrem with h0 | h1 | h2 | h3
     · simp [h0, evalOracleN, hnb, evTS pref eMax k _ _ hq1, evTS pref eMax k _ _ hq2]
     · simp only [h1, Nat.beq, Bool.false_eq_true, ↓reduceIte, evalOracleN, hnb,
        evTS pref eMax k _ _ hq2]
       cases evalOracleN k pref (decodeOracle (m / 4).unpair.2) n with
       | none => rfl
       | some a => exact evTS pref eMax k _ a hq1
     · simp only [h2, Nat.beq, Bool.false_eq_true, ↓reduceIte, evalOracleN, hnb]
       cases hy : n.unpair.2 with
       | zero => exact evTS pref eMax k _ _ hq1
       | succ y =>
        dsimp only; rw [evTS pref eMax k (m + 5) _ he]
        have hds : decodeOracle (m + 5) =
         .prec (decodeOracle (m / 4).unpair.1) (decodeOracle (m / 4).unpair.2) := by
         rw [deOS]; simp [h2]
        rw [hds]
        cases evalOracleN k pref
         (.prec (decodeOracle (m / 4).unpair.1) (decodeOracle (m / 4).unpair.2))
         (Nat.pair n.unpair.1 y) with
        | none => rfl
        | some i => exact evTS pref eMax k _ _ hq2
     · simp only [h3, Nat.beq, Bool.false_eq_true, ↓reduceIte, evalOracleN, hnb,
        evTS pref eMax k _ _ hq]
       cases evalOracleN k pref (decodeOracle (m / 4)) (Nat.pair n.unpair.1 n.unpair.2) with
       | none => rfl
       | some z =>
        cases hzb : Nat.beq z 0
        · simp only [evTS pref eMax k (m + 5) _ he]
          have hds : decodeOracle (m + 5) = .rfind' (decodeOracle (m / 4)) := by
           rw [deOS]; simp [h3]
          rw [hds]
        · dsimp only [Option.bind]; simp only [hzb, ↓reduceIte]
private lemma prIZ : Primrec (fun n : ℕ => Nat.beq n 0) :=
 (Primrec.nat_rec' Primrec.id (Primrec.const true) (Primrec.const false).to₂).of_eq fun n => by
  cases n <;> rfl
private lemma prNB : Primrec₂ Nat.beq := (prIZ.comp (Primrec.nat_add.comp Primrec.nat_sub
  (Primrec.nat_sub.comp Primrec.snd Primrec.fst))).of_eq fun p => by
  rcases p with ⟨a, b⟩
  by_cases h : a = b
  · subst h; simp
  · have hd : a - b + (b - a) ≠ 0 := by omega
    have h1 : Nat.beq (a - b + (b - a)) 0 = false := by
     cases hb : Nat.beq (a - b + (b - a)) 0; · rfl
     exact absurd ((naBET _ _).mp hb) hd
    have h2 : Nat.beq a b = false := by
     cases hb : Nat.beq a b; · rfl
     exact absurd ((naBET _ _).mp hb) h
    rw [h1, h2]
private lemma prNB1 : Primrec₂ Nat.blt :=
 (prIZ.comp (Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst)
  Primrec.snd)).of_eq fun p => by
  rcases p with ⟨a, b⟩
  by_cases h : a < b
  · have hd : a + 1 - b = 0 := by omega
    rw [hd, (naBET1 a b).mpr h]; rfl
  · have hd : a + 1 - b ≠ 0 := by omega
    have h1 : Nat.beq (a + 1 - b) 0 = false := by
     cases hb : Nat.beq (a + 1 - b) 0; · rfl
     exact absurd ((naBET _ _).mp hb) hd
    have h2 : Nat.blt a b = false := by
     cases hb : Nat.blt a b; · rfl
     exact absurd ((naBET1 a b).mp hb) h
    rw [h1, h2]
private lemma prETL :
 Primrec (fun q : (ℕ × List (Option ℕ)) × (ℕ × ℕ) =>
  evTL q.1.1 q.1.2 q.2.1 q.2.2) := by
 have hcond : Primrec (fun q : (ℕ × List (Option ℕ)) × (ℕ × ℕ) => Nat.blt q.2.2 q.1.1) :=
  prNB1.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
 have hidx : Primrec (fun q : (ℕ × List (Option ℕ)) × (ℕ × ℕ) =>
  q.2.1 * q.1.1 + q.2.2) :=
  Primrec.nat_add.comp
   (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
   (Primrec.snd.comp Primrec.snd)
 have hget : Primrec (fun q : (ℕ × List (Option ℕ)) × (ℕ × ℕ) =>
  (q.1.2[q.2.1 * q.1.1 + q.2.2]?).join) :=
  Primrec.option_bind (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hidx)
   Primrec.snd.to₂
 exact (Primrec.cond hcond hget (Primrec.const none)).of_eq fun q => by
  unfold evTL; cases Nat.blt q.2.2 q.1.1 <;> rfl
private lemma prETC :
 Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  evTC q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
 let lk : ((List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) → ℕ) →
  ((List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) → ℕ) →
  (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) → Option ℕ :=
  fun fe fn q => evTL q.1.2.1 q.1.2.2 (fe q) (fn q)
 have hlk : ∀ {fe fn}, Primrec fe → Primrec fn → Primrec (lk fe fn) := fun hfe hfn =>
  prETL.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair hfe hfn))
 have he : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) => q.2.1) :=
  Primrec.fst.comp Primrec.snd
 have hn : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) => q.2.2) :=
  Primrec.snd.comp Primrec.snd
 have hn1 := Primrec.fst.comp (Primrec.unpair.comp hn)
 have hn2 := Primrec.snd.comp (Primrec.unpair.comp hn)
 have hm := Primrec.nat_sub.comp he (Primrec.const 5)
 have hqv := Primrec.nat_div.comp hm (Primrec.const 4)
 have hrv := Primrec.nat_mod.comp hm (Primrec.const 4)
 have hq1 := Primrec.fst.comp (Primrec.unpair.comp hqv)
 have hq2 := Primrec.snd.comp (Primrec.unpair.comp hqv)
 have hpairB : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  (lk (fun q => ((q.2.1 - 5) / 4).unpair.1) (fun q => q.2.2) q).bind fun a =>
   (lk (fun q => ((q.2.1 - 5) / 4).unpair.2) (fun q => q.2.2) q).map fun b =>
    Nat.pair a b) :=
  Primrec.option_bind (hlk hq1 hn) (Primrec.option_map ((hlk hq2 hn).comp Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
 have hcompB : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  (lk (fun q => ((q.2.1 - 5) / 4).unpair.2) (fun q => q.2.2) q).bind fun a =>
   evTL q.1.2.1 q.1.2.2 ((q.2.1 - 5) / 4).unpair.1 a) :=
  Primrec.option_bind (hlk hq2 hn) (prETL.comp
    (Primrec.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
     (Primrec.pair (hq1.comp Primrec.fst) Primrec.snd))).to₂
 have hprecSucc : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  (evTL q.1.2.1 q.1.2.2 q.2.1 (Nat.pair q.2.2.unpair.1 (q.2.2.unpair.2 - 1))).bind
   fun i => evTL q.1.2.1 q.1.2.2 ((q.2.1 - 5) / 4).unpair.2
    (Nat.pair q.2.2.unpair.1 (Nat.pair (q.2.2.unpair.2 - 1) i))) :=
  Primrec.option_bind
   (hlk he (Primrec₂.natPair.comp hn1 (Primrec.nat_sub.comp hn2 (Primrec.const 1))))
   (prETL.comp (Primrec.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
     (Primrec.pair (hq2.comp Primrec.fst) (Primrec₂.natPair.comp (hn1.comp Primrec.fst)
       (Primrec₂.natPair.comp ((Primrec.nat_sub.comp hn2 (Primrec.const 1)).comp Primrec.fst)
        Primrec.snd))))).to₂
 have hprecB := Primrec.cond (prNB.comp hn2 (Primrec.const 0)) (hlk hq1 hn1) hprecSucc
 have hrfindB : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  (evTL q.1.2.1 q.1.2.2 ((q.2.1 - 5) / 4)
   (Nat.pair q.2.2.unpair.1 q.2.2.unpair.2)).bind fun z =>
    cond (Nat.beq z 0) (some q.2.2.unpair.2) (evTL q.1.2.1 q.1.2.2 q.2.1
      (Nat.pair q.2.2.unpair.1 (q.2.2.unpair.2 + 1)))) :=
  Primrec.option_bind (hlk hqv (Primrec₂.natPair.comp hn1 hn2))
   (Primrec.cond (prNB.comp Primrec.snd (Primrec.const 0))
    (Primrec.option_some.comp (hn2.comp Primrec.fst))
    ((hlk he (Primrec₂.natPair.comp hn1 (Primrec.succ.comp hn2))).comp Primrec.fst)).to₂
 have hge5 := Primrec.cond (prNB.comp hrv (Primrec.const 0)) hpairB
   (Primrec.cond (prNB.comp hrv (Primrec.const 1)) hcompB
    (Primrec.cond (prNB.comp hrv (Primrec.const 2)) hprecB hrfindB))
 have horacle : Primrec (fun q : (List Bool × (ℕ × List (Option ℕ))) × (ℕ × ℕ) =>
  (q.1.1[q.2.2]?).map fun b => cond b 1 0) :=
  Primrec.option_map (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) hn)
   (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂
 have hall := Primrec.cond (prNB.comp he (Primrec.const 0)) (Primrec.const (some 0))
   (Primrec.cond (prNB.comp he (Primrec.const 1)) (Primrec.option_some.comp (Primrec.succ.comp hn))
    (Primrec.cond (prNB.comp he (Primrec.const 2)) (Primrec.option_some.comp hn1)
     (Primrec.cond (prNB.comp he (Primrec.const 3)) (Primrec.option_some.comp hn2)
      (Primrec.cond (prNB.comp he (Primrec.const 4)) horacle hge5))))
 refine hall.of_eq fun q => ?_
 rcases q with ⟨⟨pref, k, tab⟩, e, n⟩
 match e with
 | 0 => rfl
 | 1 => rfl
 | 2 => rfl
 | 3 => rfl
 | 4 => rfl
 | m + 5 =>
  have hsub : m + 5 - 5 = m := by omega
  have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · simp only [evTC, lk, hsub, h0, Nat.beq, ↓reduceIte, Bool.cond_true]; rfl
  · simp only [evTC, lk, hsub, h1, Nat.beq, Bool.false_eq_true, ↓reduceIte,
     Bool.cond_false, Bool.cond_true]
  · simp only [evTC, lk, hsub, h2, Nat.beq, Bool.false_eq_true, ↓reduceIte,
     Bool.cond_false, Bool.cond_true]
    cases n.unpair.2 <;> rfl
  · simp only [evTC, lk, hsub, h3, Nat.beq, Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
    cases evTL k tab (m / 4) (Nat.pair n.unpair.1 n.unpair.2) with
    | none => rfl
    | some z => dsimp only [Option.bind]; cases Nat.beq z 0 <;> rfl

/-- The universal bounded-fuel oracle evaluator `evalOracleN` is primitive recursive in the fuel,
oracle prefix, Godel code, and input. -/
theorem primrec_evalOracleN :
    Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) =>
      evalOracleN q.1.1 q.1.2 (decodeOracle q.2.1) q.2.2) := by
 have htab : Primrec (fun p : (List Bool × ℕ) × ℕ => evT p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : (List Bool × ℕ) × ℕ) (s : ℕ × List (Option ℕ)) =>
   (List.range ((p.1.2 + 1) * (s.1 + 1))).map fun idx =>
    evTC p.1.1 s.1 s.2 (idx / (s.1 + 1)) (idx % (s.1 + 1))) := by
   have hlen : Primrec (fun s : ((List Bool × ℕ) × ℕ) × (ℕ × List (Option ℕ)) =>
    (s.1.1.2 + 1) * (s.2.1 + 1)) :=
    Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
     (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
   have hkp1 : Primrec (fun t : (((List Bool × ℕ) × ℕ) × (ℕ × List (Option ℕ))) × ℕ =>
    t.1.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
   have hcell : Primrec₂ (fun (s : ((List Bool × ℕ) × ℕ) × (ℕ × List (Option ℕ))) (idx : ℕ) =>
    evTC s.1.1.1 s.2.1 s.2.2 (idx / (s.2.1 + 1)) (idx % (s.2.1 + 1))) :=
    (prETC.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
       (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.nat_div.comp Primrec.snd hkp1)
       (Primrec.nat_mod.comp Primrec.snd hkp1)))).to₂
   exact (Primrec.list_map (Primrec.list_range.comp hlen) hcell).to₂
  exact (Primrec.nat_rec' (Primrec.snd (α := List Bool × ℕ) (β := ℕ))
   (Primrec.const ([] : List (Option ℕ))) hstep).of_eq fun p => by
   induction p.2 with
   | zero => rfl
   | succ k ih => dsimp only [evT]; rw [ih]
 have hfull : Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) =>
  evTL q.1.1 (evT q.1.2 q.2.1 q.1.1) q.2.1 q.2.2) :=
  prETL.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (htab.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst))))
    Primrec.snd)
 exact hfull.of_eq fun q => evTS q.1.2 q.2.1 q.1.1 q.2.1 q.2.2 le_rfl

private def orI : OracleCode := .pair .left .right
private def orC : ℕ → OracleCode
 | 0 => .zero
 | n + 1 => .comp .succ (orC n)
private def emPC : Nat.Partrec.Code → OracleCode
 | .zero => .zero
 | .succ => .succ
 | .left => .left
 | .right => .right
 | .pair cf cg => .pair (emPC cf) (emPC cg)
 | .comp cf cg => .comp (emPC cf) (emPC cg)
 | .prec cf cg => .prec (emPC cf) (emPC cg)
 | .rfind' cf => .rfind' (emPC cf)
private lemma evOI (x : ℕ → Bool) (n : ℕ) :
 evalOracle x orI n = Part.some n := by
 simp [orI, evalOracle, Seq.seq]
private lemma evOC (x : ℕ → Bool) (k n : ℕ) :
 evalOracle x (orC k) n = Part.some k := by
 induction k with
 | zero => rfl
 | succ k ih => simp [orC, evalOracle, ih]
private lemma evOEP (x : ℕ → Bool) (c : Nat.Partrec.Code) :
 evalOracle x (emPC c) = c.eval := by
 induction c with
 | zero => rfl
 | succ => rfl
 | left => rfl
 | right => rfl
 | pair cf cg ihf ihg => ext n; simp [emPC, evalOracle, Nat.Partrec.Code.eval, ihf, ihg]
 | comp cf cg ihf ihg => ext n; simp [emPC, evalOracle, Nat.Partrec.Code.eval, ihf, ihg]
 | prec cf cg ihf ihg =>
  ext n; simp only [emPC, evalOracle, Nat.Partrec.Code.eval, Nat.unpaired, ihf, ihg]
 | rfind' cf ihf =>
  ext n v; simp only [emPC, evalOracle, Nat.Partrec.Code.eval, Nat.unpaired, ihf]
  refine Iff.of_eq (congrArg (fun g => v ∈ Part.map (· + n.unpair.2) (Nat.rfind g)) ?_)
  funext m; exact congrArg (· <$> cf.eval (Nat.pair n.unpair.1 (m + n.unpair.2)))
   (funext fun z => by cases z <;> rfl)
private lemma emPCI : Function.Injective emPC := by
 intro c₁ c₂ h
 induction c₁ generalizing c₂ with
 | zero => cases c₂ <;> first | rfl | cases h
 | succ => cases c₂ <;> first | rfl | cases h
 | left => cases c₂ <;> first | rfl | cases h
 | right => cases c₂ <;> first | rfl | cases h
 | pair cf cg ihf ihg =>
  cases c₂ <;> simp only [emPC, reduceCtorEq, OracleCode.pair.injEq] at h
  exact congrArg₂ _ (ihf h.1) (ihg h.2)
 | comp cf cg ihf ihg =>
  cases c₂ <;> simp only [emPC, reduceCtorEq, OracleCode.comp.injEq] at h
  exact congrArg₂ _ (ihf h.1) (ihg h.2)
 | prec cf cg ihf ihg =>
  cases c₂ <;> simp only [emPC, reduceCtorEq, OracleCode.prec.injEq] at h
  exact congrArg₂ _ (ihf h.1) (ihg h.2)
 | rfind' cf ihf =>
  cases c₂ <;> simp only [emPC, reduceCtorEq, OracleCode.rfind'.injEq] at h
  exact congrArg _ (ihf h)
private def enES (tbl : List ℕ) (m : ℕ) : ℕ :=
 if Nat.blt m 4 then m
 else
  let k := m - 4
  let q := k / 4
  let r := k % 4
  let bp := 4 * Nat.pair ((tbl[q.unpair.1]?).getD 0) ((tbl[q.unpair.2]?).getD 0)
  if Nat.beq r 0 then bp + 5
  else if Nat.beq r 1 then bp + 7
  else if Nat.beq r 2 then bp + 6
  else 4 * ((tbl[q]?).getD 0) + 8
private lemma prEES : Primrec₂ enES := by
 have hk : Primrec (fun p : List ℕ × ℕ => p.2 - 4) :=
  Primrec.nat_sub.comp Primrec.snd (Primrec.const 4)
 have hq : Primrec (fun p : List ℕ × ℕ => (p.2 - 4) / 4) :=
  Primrec.nat_div.comp hk (Primrec.const 4)
 have hr : Primrec (fun p : List ℕ × ℕ => (p.2 - 4) % 4) :=
  Primrec.nat_mod.comp hk (Primrec.const 4)
 have hlk : ∀ {f : List ℕ × ℕ → ℕ}, Primrec f →
  Primrec (fun p : List ℕ × ℕ => (p.1[f p]?).getD 0) :=
  fun hf => Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst hf) (Primrec.const 0)
 have hbp : Primrec (fun p : List ℕ × ℕ =>
  4 * Nat.pair ((p.1[((p.2 - 4) / 4).unpair.1]?).getD 0)
   ((p.1[((p.2 - 4) / 4).unpair.2]?).getD 0)) :=
  Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp
   (hlk ((Primrec.fst.comp Primrec.unpair).comp hq))
   (hlk ((Primrec.snd.comp Primrec.unpair).comp hq)))
 have hbr := Primrec.cond (prNB.comp hr (Primrec.const 0))
  (Primrec.nat_add.comp hbp (Primrec.const 5))
  (Primrec.cond (prNB.comp hr (Primrec.const 1)) (Primrec.nat_add.comp hbp (Primrec.const 7))
   (Primrec.cond (prNB.comp hr (Primrec.const 2)) (Primrec.nat_add.comp hbp (Primrec.const 6))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (hlk hq)) (Primrec.const 8))))
 have h1 : Primrec (fun p : List ℕ × ℕ => enES p.1 p.2) :=
  (Primrec.cond (prNB1.comp Primrec.snd (Primrec.const 4))
   Primrec.snd hbr).of_eq fun ⟨tbl, m⟩ => by
   unfold enES; dsimp only
   cases Nat.blt m 4 <;> simp only [cond, Bool.false_eq_true, ↓reduceIte]
   cases Nat.beq ((m - 4) % 4) 0 <;> cases Nat.beq ((m - 4) % 4) 1 <;>
    cases Nat.beq ((m - 4) % 4) 2 <;> rfl
 exact h1.to₂
private lemma prEEP :
 Primrec (fun c : Nat.Partrec.Code => encodeOracle (emPC c)) := by
 let tbl : ℕ → List ℕ := fun N =>
  (List.range N).foldl (fun acc m => acc ++ [enES acc m]) []
 have htbl_len : ∀ N, (tbl N).length = N := fun N => by
  induction N with
  | zero => rfl
  | succ N ih => simp [tbl, List.range_succ, ih]
 have htbl_get : ∀ {m N}, m < N → (tbl N)[m]? = some (enES (tbl m) m) := by
  intro m N hlt; induction N with
  | zero => omega
  | succ N ih =>
   simp only [tbl, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
   rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | rfl
   · rw [List.getElem?_append_left (by rw [htbl_len]; exact h)]; exact ih h
   · rw [List.getElem?_append_right (by rw [htbl_len]), htbl_len, Nat.sub_self]; rfl
 have hval : ∀ c : Nat.Partrec.Code, enES (tbl (Encodable.encode c)) (Encodable.encode c) =
   encodeOracle (emPC c) := fun c => by
  have henc : ∀ d, Encodable.encode d = Nat.Partrec.Code.encodeCode d := fun _ => rfl
  rw [henc]
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg =>
   set p := Nat.pair (Nat.Partrec.Code.encodeCode cf) (Nat.Partrec.Code.encodeCode cg)
   have hm : Nat.Partrec.Code.encodeCode (cf.pair cg) = 4 * p + 4 := by
    simp only [Nat.Partrec.Code.encodeCode]; omega
   have hf : Nat.Partrec.Code.encodeCode cf < 4 * p + 4 := by
    have := Nat.left_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   have hg : Nat.Partrec.Code.encodeCode cg < 4 * p + 4 := by
    have := Nat.right_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   rw [hm]; unfold enES
   have hnb : Nat.blt (4 * p + 4) 4 = false := by
    cases hc : Nat.blt (4 * p + 4) 4; · rfl
    have := (naBET1 _ _).mp hc; omega
   simp only [hnb, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
    show 4 * p / 4 = p by omega, show 4 * p % 4 = 0 by omega, Nat.beq_refl,
    show p.unpair.1 = cf.encodeCode from congrArg Prod.fst (Nat.unpair_pair _ _),
    show p.unpair.2 = cg.encodeCode from congrArg Prod.snd (Nat.unpair_pair _ _),
    htbl_get hf, htbl_get hg, Option.getD_some, ihf, ihg, emPC, encodeOracle]
  | comp cf cg ihf ihg =>
   set p := Nat.pair (Nat.Partrec.Code.encodeCode cf) (Nat.Partrec.Code.encodeCode cg)
   have hm : Nat.Partrec.Code.encodeCode (cf.comp cg) = 4 * p + 6 := by
    simp only [Nat.Partrec.Code.encodeCode]; omega
   have hf : Nat.Partrec.Code.encodeCode cf < 4 * p + 6 := by
    have := Nat.left_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   have hg : Nat.Partrec.Code.encodeCode cg < 4 * p + 6 := by
    have := Nat.right_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   rw [hm]; unfold enES
   have hnb : Nat.blt (4 * p + 6) 4 = false := by
    cases hc : Nat.blt (4 * p + 6) 4; · rfl
    have := (naBET1 _ _).mp hc; omega
   simp only [hnb, Bool.false_eq_true, ↓reduceIte, show 4 * p + 6 - 4 = 4 * p + 2 by omega,
    show (4 * p + 2) / 4 = p by omega, show (4 * p + 2) % 4 = 2 by omega, Nat.beq,
    show p.unpair.1 = cf.encodeCode from congrArg Prod.fst (Nat.unpair_pair _ _),
    show p.unpair.2 = cg.encodeCode from congrArg Prod.snd (Nat.unpair_pair _ _),
    htbl_get hf, htbl_get hg, Option.getD_some, ihf, ihg, emPC, encodeOracle]
  | prec cf cg ihf ihg =>
   set p := Nat.pair (Nat.Partrec.Code.encodeCode cf) (Nat.Partrec.Code.encodeCode cg)
   have hm : Nat.Partrec.Code.encodeCode (cf.prec cg) = 4 * p + 5 := by
    simp only [Nat.Partrec.Code.encodeCode]; omega
   have hf : Nat.Partrec.Code.encodeCode cf < 4 * p + 5 := by
    have := Nat.left_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   have hg : Nat.Partrec.Code.encodeCode cg < 4 * p + 5 := by
    have := Nat.right_le_pair (Nat.Partrec.Code.encodeCode cf)
     (Nat.Partrec.Code.encodeCode cg); omega
   rw [hm]; unfold enES
   have hnb : Nat.blt (4 * p + 5) 4 = false := by
    cases hc : Nat.blt (4 * p + 5) 4; · rfl
    have := (naBET1 _ _).mp hc; omega
   simp only [hnb, Bool.false_eq_true, ↓reduceIte, show 4 * p + 5 - 4 = 4 * p + 1 by omega,
    show (4 * p + 1) / 4 = p by omega, show (4 * p + 1) % 4 = 1 by omega, Nat.beq,
    show p.unpair.1 = cf.encodeCode from congrArg Prod.fst (Nat.unpair_pair _ _),
    show p.unpair.2 = cg.encodeCode from congrArg Prod.snd (Nat.unpair_pair _ _),
    htbl_get hf, htbl_get hg, Option.getD_some, ihf, ihg, emPC, encodeOracle]
  | rfind' cf ihf =>
   set q := Nat.Partrec.Code.encodeCode cf
   have hm : Nat.Partrec.Code.encodeCode cf.rfind' = 4 * q + 7 := by
    simp only [Nat.Partrec.Code.encodeCode]; omega
   have hf : q < 4 * q + 7 := by omega
   rw [hm]; unfold enES
   have hnb : Nat.blt (4 * q + 7) 4 = false := by
    cases hc : Nat.blt (4 * q + 7) 4; · rfl
    have := (naBET1 _ _).mp hc; omega
   simp only [hnb, Bool.false_eq_true, ↓reduceIte, show 4 * q + 7 - 4 = 4 * q + 3 by omega,
    show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega, Nat.beq,
    htbl_get hf, Option.getD_some, ihf, emPC, encodeOracle]
 have htblP : Primrec (fun c : Nat.Partrec.Code => tbl (Encodable.encode c)) :=
  Primrec.list_foldl (Primrec.list_range.comp Primrec.encode) (Primrec.const [])
   (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_cons.comp (prEES.comp (Primrec.fst.comp Primrec.snd)
     (Primrec.snd.comp Primrec.snd)) (Primrec.const []))).to₂
 exact (prEES.comp htblP Primrec.encode).of_eq hval
private lemma exRBP : ∃ c : OracleCode, ∀ (x : ℕ → Bool) (k : ℕ),
  Encodable.encode (boolPrefix x k) ∈ evalOracle x c k := by
 have happ : Primrec (fun p : ℕ =>
  let l : List Bool := (Encodable.decode (α := List Bool) p.unpair.1).getD []
  Encodable.encode (l ++ [Nat.beq p.unpair.2 1])) := by
  have hl : Primrec (fun p : ℕ =>
   (Encodable.decode (α := List Bool) p.unpair.1).getD []) :=
   Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.const [])
  have hb : Primrec (fun p : ℕ => [Nat.beq p.unpair.2 1]) := Primrec.list_cons.comp
    (prNB.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
    (Primrec.const [])
  exact Primrec.encode.comp (Primrec.list_append.comp hl hb)
 rcases Nat.Partrec.Code.exists_code.mp happ.to_comp.partrec with ⟨cApp, hcApp⟩
 let step : OracleCode := .comp (emPC cApp)
   (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))
 let recC : OracleCode := .prec (orC (Encodable.encode ([] : List Bool))) step
 refine ⟨.comp recC (.pair .zero orI), fun x k => ?_⟩
 have hrec : ∀ m, evalOracle x recC (Nat.pair 0 m) =
  Part.some (Encodable.encode (boolPrefix x m)) := by
  intro m
  induction m with
  | zero => simp [recC, evalOracle, Nat.unpaired, evOC, boolPrefix]
  | succ y ih =>
   have hrec_eq : evalOracle x recC (Nat.pair 0 (y + 1)) =
    evalOracle x recC (Nat.pair 0 y) >>= fun i =>
     evalOracle x step (Nat.pair 0 (Nat.pair y i)) := by
    simp [recC, evalOracle, Nat.unpaired]
   rw [hrec_eq, ih, paBD, Part.bind_some]
   simp only [step, evalOracle, evOEP, hcApp, Seq.seq, Part.map_eq_map,
    Nat.unpair_pair, Part.bind_some, Encodable.decode_nat, Part.coe_some]
   have hcomp : (fun p : ℕ =>
    Encodable.encode (((Encodable.decode (α := List Bool) p.unpair.1).getD []) ++
     [Nat.beq p.unpair.2 1])) (Nat.pair (Encodable.encode (boolPrefix x y))
     (cond (x y) 1 0)) = Encodable.encode (boolPrefix x (y + 1)) := by
    simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some, boolPrefix]
    cases x y <;> rfl
   simpa using congrArg Part.some hcomp
 simp [evalOracle, evOI, Seq.seq, pfPA, Part.map_eq_map, pfSB, hrec]

/-- Church-Turing and Kleene equivalence for `OracleCode`: the partial functions computed by
`OracleCode` on oracle `x : Nat -> Bool` are precisely the partial functions `Nat.RecursiveIn` the
single-bit query oracle of `x`. -/
theorem exists_oracleCode_iff_recursiveIn (x : ℕ → Bool) (f : ℕ →. ℕ) :
    (∃ c : OracleCode, evalOracle x c = f) ↔
      Nat.RecursiveIn {fun n : ℕ => Part.some (cond (x n) 1 0)} f := by
 let g : ℕ →. ℕ := fun n => Part.some (cond (x n) 1 0)
 have hadd : Nat.RecursiveIn {g} (fun p : ℕ => Part.some (p.unpair.1 + p.unpair.2)) :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.mp (Primrec.nat_add.comp
   (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).to_comp.partrec)
 refine ⟨?_, ?_⟩
 · rintro ⟨c, rfl⟩
   induction c with
   | zero => exact Nat.RecursiveIn.zero
   | succ => exact Nat.RecursiveIn.succ
   | left => exact Nat.RecursiveIn.left
   | right => exact Nat.RecursiveIn.right
   | oracle => exact Nat.RecursiveIn.oracle g rfl
   | pair cf cg ihf ihg => exact Nat.RecursiveIn.pair ihf ihg
   | comp cf cg ihf ihg => exact Nat.RecursiveIn.comp ihf ihg
   | prec cf cg ihf ihg => exact Nat.RecursiveIn.prec ihf ihg
   | rfind' cf ihf =>
    have harg : Nat.RecursiveIn {g} (fun q : ℕ =>
     Part.some (Nat.pair q.unpair.1.unpair.1 (q.unpair.2 + q.unpair.1.unpair.2))) :=
     (Nat.RecursiveIn.pair (Nat.RecursiveIn.comp Nat.RecursiveIn.left Nat.RecursiveIn.left)
      (Nat.RecursiveIn.comp hadd (Nat.RecursiveIn.pair Nat.RecursiveIn.right
        (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.left)))).of_eq fun q => by
      simp [Seq.seq, Part.map_eq_map]
    have hrf := Nat.RecursiveIn.rfind (Nat.RecursiveIn.comp ihf harg)
    have htot := Nat.RecursiveIn.comp hadd (Nat.RecursiveIn.pair hrf Nat.RecursiveIn.right)
    have hrf_eq : Nat.RecursiveIn {g} (fun p : ℕ =>
     Nat.rfind fun m => Part.map (fun z => Nat.beq z 0)
      (evalOracle x cf (Nat.pair p.unpair.1 (m + p.unpair.2)))) :=
     hrf.of_eq fun q => by
      refine congrArg Nat.rfind (funext fun m => ?_)
      simp only [Nat.unpair_pair, pfSB, Part.map_eq_map]
      exact congrArg (fun h => Part.map h _) (funext fun z => by cases z <;> rfl)
    clear htot
    refine (Nat.RecursiveIn.comp hadd
     (Nat.RecursiveIn.pair hrf_eq Nat.RecursiveIn.right)).of_eq fun q => ?_
    ext v
    change v ∈ ((Nat.pair <$> (Nat.rfind fun m => Part.map (fun z => Nat.beq z 0)
     (evalOracle x cf (Nat.pair q.unpair.1 (m + q.unpair.2)))) <*> Part.some q.unpair.2) >>=
     fun r => Part.some (r.unpair.1 + r.unpair.2)) ↔ _
    simp only [evalOracle, Nat.unpaired, Seq.seq, Part.map_eq_map, Part.map_some,
     Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff]
    exact ⟨fun ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, hv⟩ =>
     ⟨d, hd, by simpa [Nat.unpair_pair] using hv.symm⟩,
     fun ⟨d, hd, hv⟩ => ⟨Nat.pair d q.unpair.2, ⟨Nat.pair d, ⟨d, hd, rfl⟩, rfl⟩,
      by simp [Nat.unpair_pair, hv]⟩⟩
 · intro hr
   induction hr with
   | zero => exact ⟨.zero, rfl⟩
   | succ => exact ⟨.succ, rfl⟩
   | left => exact ⟨.left, rfl⟩
   | right => exact ⟨.right, rfl⟩
   | oracle h hh =>
    rw [Set.mem_singleton_iff.mp hh]; exact ⟨.oracle, rfl⟩
   | pair _ _ ihf ihg =>
    rcases ihf with ⟨cf, rfl⟩
    rcases ihg with ⟨cg, rfl⟩
    exact ⟨.pair cf cg, rfl⟩
   | comp _ _ ihf ihg =>
    rcases ihf with ⟨cf, rfl⟩
    rcases ihg with ⟨cg, rfl⟩
    exact ⟨.comp cf cg, rfl⟩
   | prec _ _ ihf ihg =>
    rcases ihf with ⟨cf, rfl⟩
    rcases ihg with ⟨cg, rfl⟩
    exact ⟨.prec cf cg, rfl⟩
   | rfind _ ihf =>
    rcases ihf with ⟨cf, rfl⟩
    refine ⟨.comp (.rfind' cf) (.pair orI .zero), ?_⟩
    ext a v
    simp only [evalOracle, evOI, Seq.seq, Nat.unpaired, Part.map_eq_map,
     paBD, pfPA, Part.map_some, Part.bind_some, Nat.unpair_pair,
     add_zero, Part.mem_map_iff, exists_eq_right]
    refine Iff.of_eq (congrArg (fun g => v ∈ Nat.rfind g) ?_)
    funext m; exact congrArg (fun h => Part.map h (evalOracle x cf (Nat.pair a m)))
     (funext fun z => by cases z <;> rfl)

private lemma orEAU {c : OracleCode} {x : ℕ → Bool} {t : ℕ} {b₁ b₂ : Bool}
 (h₁ : OracleEmitsAt c x t b₁) (h₂ : OracleEmitsAt c x t b₂) : b₁ = b₂ := by
 have heq : cond b₁ (2 : ℕ) 1 = cond b₂ 2 1 := Part.mem_unique h₁.2 h₂.2
 cases b₁ <;> cases b₂ <;> simp at heq ⊢
private lemma isNEU {c : OracleCode} {x : ℕ → Bool} :
 ∀ {n t₁ t₂ : ℕ}, IsNthEmission c x n t₁ → IsNthEmission c x n t₂ → t₁ = t₂
 | 0, t₁, t₂, h₁, h₂ => by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd h₁.1 (h₂.2 t₁ hlt)
  · exact heq
  · exact absurd h₂.1 (h₁.2 t₂ hgt)
 | n + 1, t₁, t₂, h₁, h₂ => by
  rcases h₁ with ⟨he₁, u₁, hu₁, hn₁, hg₁⟩
  rcases h₂ with ⟨he₂, u₂, hu₂, hn₂, hg₂⟩
  have hu : u₁ = u₂ := isNEU hn₁ hn₂
  subst hu
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd he₁ (hg₂ t₁ hu₁ hlt)
  · exact heq
  · exact absurd he₂ (hg₁ t₂ hu₂ hgt)
private lemma deCMU {c : OracleCode} {f₁ f₂ : (ℕ → Bool) → (ℕ → Bool)}
 (h₁ : DefinesCantorMap c f₁) (h₂ : DefinesCantorMap c f₂) : f₁ = f₂ := by
 funext x n
 rcases h₁ x n with ⟨t₁, hn₁, he₁⟩
 rcases h₂ x n with ⟨t₂, hn₂, he₂⟩
 have ht : t₁ = t₂ := isNEU hn₁ hn₂
 subst ht; exact orEAU he₁ he₂
private lemma isNEA {c : OracleCode} {x : ℕ → Bool} {n t : ℕ}
 (h : IsNthEmission c x n t) : OracleStepAlive c x (t + 1) := by
 have hem : ∃ b, OracleEmitsAt c x t b := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1
 rcases hem with ⟨b, hal, hbt⟩
 intro s hs
 rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
 · exact hal s hlt
 · refine ⟨cond b 2 1, hbt, ?_⟩
   cases b <;> simp
private lemma isNEC {c : OracleCode} {x y : ℕ → Bool} {T : ℕ}
 (heq : ∀ s ≤ T, ∀ v, v ∈ evalOracle x c s ↔ v ∈ evalOracle y c s) :
 ∀ {n t : ℕ}, t ≤ T → (IsNthEmission c x n t ↔ IsNthEmission c y n t) := by
 have hem : ∀ s ≤ T, ∀ b, OracleEmitsAt c x s b ↔ OracleEmitsAt c y s b := by
  intro s hs b; simp only [OracleEmitsAt, OracleStepAlive]
  refine and_congr (forall₂_congr fun r hr => exists_congr fun v =>
   and_congr_left fun _ => heq r (by omega) v) (heq s hs _)
 intro n
 induction n with
 | zero =>
  intro t ht; simp only [IsNthEmission]
  exact and_congr (exists_congr (hem t ht))
   (forall₂_congr fun s hs => not_congr (exists_congr (hem s (by omega))))
 | succ n ih =>
  intro t ht; simp only [IsNthEmission]
  refine and_congr (exists_congr (hem t ht)) (exists_congr fun u => and_congr_right fun hu =>
   and_congr (ih (by omega))
    (forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun hs =>
     not_congr (exists_congr (hem s (by omega)))))
private lemma exFOA {c : OracleCode} {x : ℕ → Bool} : ∀ T : ℕ, OracleStepAlive c x T →
  ∃ K : ℕ, ∀ s < T, ∃ v < 3, evalOracleN K (boolPrefix x K) c s = some v
 | 0, _ => ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
 | T + 1, hal => by
  rcases exFOA T (fun s hs => hal s (Nat.lt_succ_of_lt hs)) with ⟨K₁, hK₁⟩
  rcases hal T (Nat.lt_succ_self T) with ⟨vT, hvT, hltT⟩
  rcases (mem_evalOracle_iff_evalOracleN x c T vT).mp hvT with ⟨K₂, hK₂⟩
  refine ⟨max K₁ K₂, fun s hs => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
  · rcases hK₁ s hlt with ⟨v, hv, hev⟩
    exact ⟨v, hv, evONL x (le_max_left K₁ K₂) hev⟩
  · exact ⟨vT, hltT, evONL x (le_max_right K₁ K₂) hK₂⟩
private lemma isOC (x : ℕ → Bool) (K : ℕ) :
 IsOpen {y : ℕ → Bool | ∀ i < K, y i = x i} := by
 have heq : {y : ℕ → Bool | ∀ i < K, y i = x i} =
  ⋂ i ∈ Finset.range K, (fun y : ℕ → Bool => y i) ⁻¹' {x i} := by
  ext y; simp
 rw [heq]
 refine isOpen_biInter_finset fun i _ => ?_
 exact (isOpen_discrete {x i}).preimage (continuous_apply i)

/-- Automatic continuity (Brouwer-Kreisel): every total map `f : (Nat -> Bool) -> (Nat -> Bool)`
defined by an oracle machine is continuous with respect to the product topology on `{0, 1}^Nat`. -/
theorem continuous_of_definesCantorMap {c : OracleCode} {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : DefinesCantorMap c f) : Continuous f := by
 refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_
 rcases hf x n with ⟨t, hnt, hemt⟩
 rcases exFOA (t + 1) (isNEA hnt) with ⟨K, hK⟩
 rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
 refine Filter.mem_of_superset ((isOC x K).mem_nhds fun _ _ => rfl) ?_
 intro y hy
 have hpref : boolPrefix y K = boolPrefix x K := boPEO hy
 have heval : ∀ s ≤ t, ∀ v, v ∈ evalOracle x c s ↔ v ∈ evalOracle y c s := by
  intro s hs v
  rcases hK s (Nat.lt_succ_of_le hs) with ⟨w, _, hw⟩
  have hwx : w ∈ evalOracle x c s := evONS hw
  have hwy : w ∈ evalOracle y c s := evONS (hpref ▸ hw)
  exact ⟨fun hv => Part.mem_unique hv hwx ▸ hwy, fun hv => Part.mem_unique hv hwy ▸ hwx⟩
 have hnty : IsNthEmission c y n t := (isNEC heval le_rfl).mp hnt
 have hemty : OracleEmitsAt c y t (f x n) :=
  ⟨fun s hs => by
   rcases hemt.1 s hs with ⟨v, hv, hlt⟩
   exact ⟨v, (heval s (Nat.le_of_lt hs) v).mp hv, hlt⟩,
   (heval t le_rfl _).mp hemt.2⟩
 rcases hf y n with ⟨t', hnt', hemt'⟩
 have htt : t' = t := isNEU hnt' hnty
 subst htt; exact orEAU hemt' hemty

/-- An oracle machine defines a homeomorphism of `X = {0, 1}^Nat` if and only if it defines a
bijective total map `X -> X` (continuity of both the map and its inverse are automatic). -/
theorem exists_definesCantorHomeo_iff_bijective (c : OracleCode) :
    (∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool), DefinesCantorHomeo c h) ↔
      ∃ f : (ℕ → Bool) → (ℕ → Bool), DefinesCantorMap c f ∧ Function.Bijective f := by
 refine ⟨fun ⟨h, hh⟩ => ⟨h, hh, h.bijective⟩, fun ⟨f, hf, hbij⟩ => ?_⟩
 exact ⟨Continuous.homeoOfEquivCompactToT2 (f :=
   Equiv.ofBijective f hbij) (continuous_of_definesCantorMap hf),
  hf⟩

private def frDC (d : OracleCode) : OracleCode := .comp (.comp (.prec (orC 1)
    (.comp (.prec (orC 2) (orC 3)) (.pair .zero (.comp .left .right))))
   (.pair .zero orI))
  d
private lemma evOFD (x : ℕ → Bool) (d : OracleCode) (n : ℕ) : evalOracle x (frDC d) n =
  (evalOracle x d n).map (fun v => match v with | 0 => 1 | 1 => 2 | _ + 2 => 3) := by
 let cl : OracleCode := .comp (.prec (orC 1)
    (.comp (.prec (orC 2) (orC 3)) (.pair .zero (.comp .left .right))))
   (.pair .zero orI)
 have hcl : ∀ v, evalOracle x cl v =
  Part.some (match v with | 0 => 1 | 1 => 2 | _ + 2 => 3) := by
  intro v
  cases v with
  | zero =>
   simp [cl, evalOracle, evOI, evOC, Seq.seq, Nat.unpaired, Part.map_eq_map, pfPA]
  | succ u =>
   cases u with
   | zero =>
    simp [cl, evalOracle, evOI, evOC, Seq.seq, Nat.unpaired, Part.map_eq_map, pfPA]
   | succ w =>
    have hstep : ∀ m, evalOracle x (.prec (orC 1) (.comp (.prec (orC 2) (orC 3))
       (.pair .zero (.comp .left .right)))) (Nat.pair 0 m) =
     Part.some (match m with | 0 => 1 | 1 => 2 | _ + 2 => 3) := by
     intro m
     induction m with
     | zero => simp [evalOracle, evOC, Nat.unpaired]
     | succ r ihr =>
      have he : evalOracle x (.prec (orC 1) (.comp (.prec (orC 2) (orC 3))
         (.pair .zero (.comp .left .right)))) (Nat.pair 0 (r + 1)) =
       evalOracle x (.prec (orC 1) (.comp (.prec (orC 2) (orC 3))
          (.pair .zero (.comp .left .right)))) (Nat.pair 0 r) >>= fun i =>
        evalOracle x (.comp (.prec (orC 2) (orC 3))
         (.pair .zero (.comp .left .right))) (Nat.pair 0 (Nat.pair r i)) := by
       simp [evalOracle, Nat.unpaired]
      rw [he, ihr, paBD, Part.bind_some]
      cases r with
      | zero =>
       simp [evalOracle, evOC, Seq.seq, Nat.unpaired, Part.map_eq_map, pfPA]
      | succ r' =>
       have h2 : ∀ q, evalOracle x (.prec (orC 2) (orC 3))
        (Nat.pair 0 (q + 1)) = Part.some 3 := by
        intro q
        induction q with
        | zero => simp [evalOracle, evOC, Nat.unpaired]
        | succ q ihq =>
         have he2 : evalOracle x (.prec (orC 2) (orC 3)) (Nat.pair 0 (q + 2)) =
          evalOracle x (.prec (orC 2) (orC 3))
           (Nat.pair 0 (q + 1)) >>= fun i =>
           evalOracle x (orC 3)
            (Nat.pair 0 (Nat.pair (q + 1) i)) := by
          simp [evalOracle, Nat.unpaired]
         rw [he2, ihq, paBD, Part.bind_some, evOC]
       simpa [evalOracle, Seq.seq, Part.map_eq_map, pfPA,
        pfSB, Part.map_some, Part.bind_some, Nat.unpair_pair,
        Nat.unpaired] using h2 r'
    simpa [cl, evalOracle, evOI, Seq.seq, Part.map_eq_map, paBD, pfPA] using hstep (w + 2)
 change evalOracle x (.comp cl d) n = _; ext w
 simp [evalOracle, hcl, pfMB, Part.mem_map_iff, Part.mem_some_iff, eq_comm]
private lemma isNEE {c : OracleCode} {x : ℕ → Bool}
 (hall : ∀ s, ∃ b, cond b 2 1 ∈ evalOracle x c s) :
 ∀ n, IsNthEmission c x n n := by
 have hal : ∀ t, OracleStepAlive c x t := fun t s _ => by
  rcases hall s with ⟨b, hb⟩
  refine ⟨cond b 2 1, hb, ?_⟩
  cases b <;> simp
 have hem : ∀ s, ∃ b, OracleEmitsAt c x s b := fun s => by
  rcases hall s with ⟨b, hb⟩
  exact ⟨b, hal s, hb⟩
 intro n
 induction n with
 | zero => exact ⟨hem 0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
 | succ n ih => exact ⟨hem (n + 1), n, Nat.lt_succ_self n, ih, fun s h1 h2 => by omega⟩
private lemma isNEG {c : OracleCode} {x : ℕ → Bool} : ∀ {n t : ℕ}, IsNthEmission c x n t → n ≤ t
 | 0, _, _ => Nat.zero_le _
 | _ + 1, _, ⟨_, _, hu, hnu, _⟩ => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (isNEG hnu) hu)
private lemma deCMF (d : OracleCode) (f : (ℕ → Bool) → (ℕ → Bool)) :
 DefinesCantorMap (frDC d) f ↔ DirectDefinesCantorMap d f := by
 refine ⟨?_, ?_⟩
 · intro hf x n
   have hall : ∀ s, ∃ b, cond b 1 0 ∈ evalOracle x d s := by
    intro s
    rcases hf x (s + 1) with ⟨t, hnt, _⟩
    have hst : s < t := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (isNEG hnt)
    rcases isNEA hnt s (Nat.lt_succ_of_lt hst) with ⟨v, hv, hlt⟩
    rw [evOFD, Part.mem_map_iff] at hv
    rcases hv with ⟨u, hu, rfl⟩
    match u with
    | 0 => exact ⟨false, hu⟩
    | 1 => exact ⟨true, hu⟩
    | _ + 2 => simp at hlt
   have hself : ∀ m, IsNthEmission (frDC d) x m m :=
    isNEE fun s => by
     rcases hall s with ⟨b, hb⟩
     refine ⟨b, ?_⟩
     rw [evOFD, Part.mem_map_iff]
     refine ⟨cond b 1 0, hb, ?_⟩
     cases b <;> rfl
   rcases hf x n with ⟨t, hnt, hemt⟩
   have htn : t = n := isNEU hnt (hself n)
   rw [htn] at hemt
   have hmem := hemt.2
   rw [evOFD, Part.mem_map_iff] at hmem
   rcases hmem with ⟨u, hu, hcu⟩
   cases hfx : f x n
   · rw [hfx] at hcu
     match u with
     | 0 => exact hu
     | 1 => simp at hcu
     | _ + 2 => simp at hcu
   · rw [hfx] at hcu
     match u with
     | 0 => simp at hcu
     | 1 => exact hu
     | _ + 2 => simp at hcu
 · intro hd x n
   have hself : ∀ m, IsNthEmission (frDC d) x m m :=
    isNEE fun s => by
     refine ⟨f x s, ?_⟩
     rw [evOFD, Part.mem_map_iff]
     refine ⟨cond (f x s) 1 0, hd x s, ?_⟩
     cases f x s <;> rfl
   refine ⟨n, hself n, fun s hs => isNEA (hself n) s (Nat.lt_succ_of_lt hs), ?_⟩
   rw [evOFD, Part.mem_map_iff]
   refine ⟨cond (f x n) 1 0, hd x n, ?_⟩
   cases f x n <;> rfl
private def acES (state v : ℕ) : ℕ :=
 let cnt := state.unpair.1
 let dead := state.unpair.2
 if Nat.beq dead 0 then
  if Nat.beq v 0 then Nat.pair cnt 0
  else if Nat.blt v 3 then Nat.pair (cnt + 1) 0
  else Nat.pair cnt 1
 else Nat.pair cnt 1
private def chET (n state v : ℕ) : ℕ :=
 if Nat.beq state.unpair.2 0 && Nat.beq state.unpair.1 n &&
  (Nat.beq v 1 || Nat.beq v 2) then 0 else 1
private lemma acESF (vals : ℕ → ℕ) (t : ℕ) :
 let st := (List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0)
 (st.unpair.2 = 0 ↔ ∀ s < t, vals s < 3) ∧ (st.unpair.2 = 0 →
   st.unpair.1 = ((List.range t).filter (fun s => vals s == 1 || vals s == 2)).length) := by
 induction t with
 | zero => simp
 | succ t ih =>
  rcases ih with ⟨hdead, hcnt⟩
  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
   List.filter_append, List.filter_cons, List.filter_nil]
  set prev := (List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0)
  by_cases hp : prev.unpair.2 = 0
  · have hall : ∀ s < t, vals s < 3 := hdead.mp hp
    have hc := hcnt hp
    rcases lt_or_ge (vals t) 3 with hvt | hvt
    · have hvcase : vals t = 0 ∨ vals t = 1 ∨ vals t = 2 := by omega
      rcases hvcase with h0 | h1 | h2
      · simp only [acES, hp, h0, Nat.beq, ↓reduceIte, Nat.unpair_pair, true_iff, forall_const]
        refine ⟨fun s hs => ?_, by simp [hc]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hall s hlt
        · omega
      · have hblt : Nat.blt 1 3 = true := rfl
        simp only [acES, hp, h1, Nat.beq, Bool.false_eq_true, ↓reduceIte, hblt,
         Nat.unpair_pair, true_iff, forall_const]
        refine ⟨fun s hs => ?_, by simp [hc]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hall s hlt
        · omega
      · have hblt : Nat.blt 2 3 = true := rfl
        simp only [acES, hp, h2, Nat.beq, Bool.false_eq_true, ↓reduceIte, hblt,
         Nat.unpair_pair, true_iff, forall_const]
        refine ⟨fun s hs => ?_, by simp [hc]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hall s hlt
        · omega
    · have hnz : Nat.beq (vals t) 0 = false := by
       cases h : Nat.beq (vals t) 0; · rfl
       have := (naBET _ _).mp h; omega
      have hnlt : Nat.blt (vals t) 3 = false := by
       cases h : Nat.blt (vals t) 3; · rfl
       have := (naBET1 _ _).mp h; omega
      simp only [acES, hp, Nat.beq_refl, ↓reduceIte, hnz, hnlt, Bool.false_eq_true,
       Nat.unpair_pair, one_ne_zero, false_iff, IsEmpty.forall_iff, and_true]
      intro hall'; have := hall' t (Nat.lt_succ_self t); omega
  · have hnz : Nat.beq prev.unpair.2 0 = false := by
     cases h : Nat.beq prev.unpair.2 0; · rfl
     exact absurd ((naBET _ _).mp h) hp
    simp only [acES, hnz, Bool.false_eq_true, ↓reduceIte, Nat.unpair_pair,
     one_ne_zero, false_iff, IsEmpty.forall_iff, and_true]
    intro hall'; exact hp (hdead.mpr fun s hs => hall' s (Nat.lt_succ_of_lt hs))
private lemma isNEI (c : OracleCode) (x : ℕ → Bool) (n t : ℕ) (vals : ℕ → ℕ)
 (hv : ∀ s ≤ t, vals s ∈ evalOracle x c s ∧ vals s < 3) :
 (IsNthEmission c x n t ↔ (vals t = 1 ∨ vals t = 2) ∧
  ((List.range t).filter (fun s => vals s == 1 || vals s == 2)).length = n) := by
 induction n generalizing t with
 | zero =>
  have hem : ∀ s ≤ t, (∃ b, OracleEmitsAt c x s b) ↔ (vals s = 1 ∨ vals s = 2) := by
   intro s hs
   refine ⟨fun ⟨b, _, hb⟩ => ?_, fun h12 => ?_⟩
   · have := Part.mem_unique (hv s hs).1 hb
     cases b <;> simp at this <;> omega
   · have hal : OracleStepAlive c x s := fun r hr =>
      ⟨vals r, (hv r (by omega)).1, (hv r (by omega)).2⟩
     rcases h12 with h1 | h2
     · exact ⟨false, hal, h1 ▸ (hv s hs).1⟩
     · exact ⟨true, hal, h2 ▸ (hv s hs).1⟩
  simp only [IsNthEmission, hem t le_rfl, List.length_eq_zero_iff, List.filter_eq_nil_iff,
   List.mem_range]
  refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
  rw [hem s (Nat.le_of_lt hs)]
  rcases (hv s (Nat.le_of_lt hs)).2 with hlt
  have : vals s = 0 ∨ vals s = 1 ∨ vals s = 2 := by omega
  rcases this with h | h | h <;> simp [h]
 | succ n ih =>
  have hem : ∀ s ≤ t, (∃ b, OracleEmitsAt c x s b) ↔ (vals s = 1 ∨ vals s = 2) := by
   intro s hs
   refine ⟨fun ⟨b, _, hb⟩ => ?_, fun h12 => ?_⟩
   · have := Part.mem_unique (hv s hs).1 hb
     cases b <;> simp at this <;> omega
   · have hal : OracleStepAlive c x s := fun r hr =>
      ⟨vals r, (hv r (by omega)).1, (hv r (by omega)).2⟩
     rcases h12 with h1 | h2
     · exact ⟨false, hal, h1 ▸ (hv s hs).1⟩
     · exact ⟨true, hal, h2 ▸ (hv s hs).1⟩
  simp only [IsNthEmission, hem t le_rfl]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨u, hut, hnu, hgap⟩
    rcases (ih u fun s hs => hv s (by omega)).mp hnu with ⟨hu12, hulen⟩
    have hsplit : List.range t =
     List.range u ++ (u :: (List.range (t - u - 1)).map (· + (u + 1))) := by
     refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
     simp only [List.getElem_range]
     by_cases hiu : i < u
     · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
     · rw [List.getElem_append_right (by simp; omega)]
       by_cases heq : i = u
       · subst heq; simp
       · have hpos : 0 < i - u := by omega
         have hne : i - u ≠ 0 := by omega
         obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
         simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
         omega
    rw [hsplit, List.filter_append, List.filter_cons, List.length_append]
    have hub : (vals u == 1 || vals u == 2) = true := by rcases hu12 with h | h <;> simp [h]
    have htail : List.filter (fun s => vals s == 1 || vals s == 2)
     (List.map (· + (u + 1)) (List.range (t - u - 1))) = [] := by
     rw [List.filter_eq_nil_iff]; intro s hs; simp only [List.mem_map, List.mem_range] at hs
     rcases hs with ⟨j, hj, rfl⟩
     have hno := (hem (j + (u + 1)) (by omega)).not.mp (hgap _ (by omega) (by omega))
     have hlt3 := (hv (j + (u + 1)) (by omega)).2
     have : vals (j + (u + 1)) = 0 := by omega
     simp [this]
    simp [hub, htail, hulen]
  · intro hlen
    have hex : ∀ r, (∀ s ≤ r, vals s ∈ evalOracle x c s ∧ vals s < 3) →
     ((List.range r).filter (fun s => vals s == 1 || vals s == 2)).length = n + 1 →
     ∃ u < r, (vals u = 1 ∨ vals u = 2) ∧
      ∀ s, u < s → s < r → ¬(vals s = 1 ∨ vals s = 2) := by
     intro r; induction r with
     | zero => intro _ h; simp at h
     | succ r ihr =>
      intro hv hlen
      simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
       List.length_append] at hlen
      by_cases hr12 : vals r = 1 ∨ vals r = 2
      · exact ⟨r, Nat.lt_succ_self r, hr12, fun s h1 h2 => by omega⟩
      · have hrf : (vals r == 1 || vals r == 2) = false := by
         cases h1 : vals r == 1
         · cases h2 : vals r == 2
           · rfl
           · exact absurd (Or.inr (eq_of_beq h2)) hr12
         · exact absurd (Or.inl (eq_of_beq h1)) hr12
        simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at hlen
        rcases ihr (fun s hs => hv s (Nat.le_succ_of_le hs)) hlen with
         ⟨u, hur, hu12, hgap⟩
        refine ⟨u, Nat.lt_succ_of_lt hur, hu12, fun s hus hsr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hsr with hlt | rfl
        · exact hgap s hus hlt
        · exact hr12
    rcases hex t hv hlen with ⟨u, hut, hu12, hgap⟩
    refine ⟨u, hut, (ih u fun s hs => hv s (by omega)).mpr ⟨hu12, ?_⟩,
     fun s h1 h2 => (hem s (by omega)).not.mpr (hgap s h1 h2)⟩
    have hsplit : List.range t =
     List.range u ++ (u :: (List.range (t - u - 1)).map (· + (u + 1))) := by
     refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
     simp only [List.getElem_range]
     by_cases hiu : i < u
     · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
     · rw [List.getElem_append_right (by simp; omega)]
       by_cases heq : i = u
       · subst heq; simp
       · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - u ≠ 0 by omega)
         simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
         omega
    have hub : (vals u == 1 || vals u == 2) = true := by rcases hu12 with h | h <;> simp [h]
    have htail : List.filter (fun s => vals s == 1 || vals s == 2)
     (List.map (· + (u + 1)) (List.range (t - u - 1))) = [] := by
     rw [List.filter_eq_nil_iff]; intro s hs; simp only [List.mem_map, List.mem_range] at hs
     rcases hs with ⟨j, hj, rfl⟩
     have hno := hgap (j + (u + 1)) (by omega) (by omega)
     have hlt3 := (hv (j + (u + 1)) (by omega)).2
     have : vals (j + (u + 1)) = 0 := by omega
     simp [this]
    rw [hsplit, List.filter_append, List.filter_cons, List.length_append] at hlen
    simp only [hub, ↓reduceIte, htail, List.length_cons, List.length_nil, zero_add] at hlen; omega
private lemma exTDB : ∃ toDir : OracleCode → OracleCode, Function.Injective toDir ∧
  Primrec (fun e : ℕ => encodeOracle (toDir (decodeOracle e))) ∧
  ∀ (c : OracleCode) (f : (ℕ → Bool) → (ℕ → Bool)),
   DirectDefinesCantorMap (toDir c) f ↔ DefinesCantorMap c f := by
 have haccP : Primrec (fun p : ℕ => acES p.unpair.1 p.unpair.2) := by
  have hs := Primrec.fst.comp Primrec.unpair
  have hv := Primrec.snd.comp Primrec.unpair
  have hcnt := Primrec.fst.comp (Primrec.unpair.comp hs)
  have hdead := Primrec.snd.comp (Primrec.unpair.comp hs)
  exact (Primrec.cond (prNB.comp hdead (Primrec.const 0))
   (Primrec.cond (prNB.comp hv (Primrec.const 0)) (Primrec₂.natPair.comp hcnt (Primrec.const 0))
    (Primrec.cond (prNB1.comp hv (Primrec.const 3))
     (Primrec₂.natPair.comp (Primrec.succ.comp hcnt) (Primrec.const 0))
     (Primrec₂.natPair.comp hcnt (Primrec.const 1))))
   (Primrec₂.natPair.comp hcnt (Primrec.const 1))).of_eq fun p => by
   dsimp only [acES]
   cases Nat.beq p.unpair.1.unpair.2 0 <;> cases Nat.beq p.unpair.2 0 <;>
    cases Nat.blt p.unpair.2 3 <;> rfl
 have hchkP : Primrec (fun p : ℕ =>
  chET p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2) := by
  have hn := Primrec.fst.comp Primrec.unpair
  have hst := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hv := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hb1 := prNB.comp (Primrec.snd.comp (Primrec.unpair.comp hst)) (Primrec.const 0)
  have hb2 := prNB.comp (Primrec.fst.comp (Primrec.unpair.comp hst)) hn
  have hb3 := Primrec.or.comp (prNB.comp hv (Primrec.const 1)) (prNB.comp hv (Primrec.const 2))
  exact (Primrec.cond (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3)
   (Primrec.const 0) (Primrec.const 1)).of_eq fun p => by
   unfold chET
   cases (Nat.beq p.unpair.2.unpair.1.unpair.2 0 && Nat.beq p.unpair.2.unpair.1.unpair.1
    p.unpair.1 && (Nat.beq p.unpair.2.unpair.2 1 || Nat.beq p.unpair.2.unpair.2 2)) <;> rfl
 have hsub1P : Primrec (fun v : ℕ => v - 1) := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
 rcases Nat.Partrec.Code.exists_code.mp haccP.to_comp.partrec with ⟨cAcc, hcAcc⟩
 rcases Nat.Partrec.Code.exists_code.mp hchkP.to_comp.partrec with ⟨cChk, hcChk⟩
 rcases Nat.Partrec.Code.exists_code.mp hsub1P.to_comp.partrec with ⟨cSub, hcSub⟩
 let accC : OracleCode → OracleCode := fun c =>
  .prec (orC (Nat.pair 0 0)) (.comp (emPC cAcc)
    (.pair (.comp .right .right) (.comp c (.comp .left .right))))
 let testC : OracleCode → OracleCode := fun c =>
  .comp (emPC cChk) (.pair .left (.pair (.comp (accC c) (.pair .zero .right)) (.comp c .right)))
 let findC : OracleCode → OracleCode := fun c =>
  .comp (.rfind' (testC c)) (.pair orI .zero)
 let toDir : OracleCode → OracleCode := fun c =>
  .comp (emPC cSub) (.comp c (findC c))
 have hinj : Function.Injective toDir := by
  intro c₁ c₂ h; simp only [toDir, OracleCode.comp.injEq, true_and] at h; exact h.1
 have hprim : Primrec (fun e : ℕ => encodeOracle (toDir (decodeOracle e))) := by
  let pPair : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f g e => 4 * Nat.pair (f e) (g e) + 5
  let pComp : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f g e => 4 * Nat.pair (f e) (g e) + 6
  let pPrec : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f g e => 4 * Nat.pair (f e) (g e) + 7
  let pRf : (ℕ → ℕ) → ℕ → ℕ := fun f e => 4 * f e + 8
  have hpP : ∀ {f g}, Primrec f → Primrec g → Primrec (pPair f g) := fun hf hg =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp hf hg))
    (Primrec.const 5)
  have hpC : ∀ {f g}, Primrec f → Primrec g → Primrec (pComp f g) := fun hf hg =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp hf hg))
    (Primrec.const 6)
  have hpR : ∀ {f g}, Primrec f → Primrec g → Primrec (pPrec f g) := fun hf hg =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp hf hg))
    (Primrec.const 7)
  have hpF : ∀ {f}, Primrec f → Primrec (pRf f) := fun hf =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) (Primrec.const 8)
  have hAccE := hpR (Primrec.const (encodeOracle (orC (Nat.pair 0 0))))
   (hpC (Primrec.const (encodeOracle (emPC cAcc)))
    (hpP (Primrec.const (encodeOracle (.comp .right .right)))
     (hpC Primrec.id (Primrec.const (encodeOracle (.comp .left .right))))))
  have hTestE := hpC (Primrec.const (encodeOracle (emPC cChk)))
   (hpP (Primrec.const (encodeOracle .left))
    (hpP (hpC hAccE (Primrec.const (encodeOracle (.pair .zero .right))))
     (hpC Primrec.id (Primrec.const (encodeOracle .right)))))
  have hFindE := hpC (hpF hTestE) (Primrec.const (encodeOracle (.pair orI .zero)))
  have hTotE := hpC (Primrec.const (encodeOracle (emPC cSub))) (hpC Primrec.id hFindE)
  exact hTotE.of_eq fun e => by
   simp [toDir, findC, testC, accC, pPair, pComp, pPrec, pRf, encodeOracle,
    decodeOracle_encodeOracle_bijection.2]
 refine ⟨toDir, hinj, hprim, fun c f => ?_⟩
 have hacc_spec : ∀ x t st, st ∈ evalOracle x (accC c) (Nat.pair 0 t) ↔
  ∃ vals : ℕ → ℕ, (∀ s < t, vals s ∈ evalOracle x c s) ∧
   st = (List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0) := by
  intro x t
  induction t with
  | zero =>
   intro st
   have h0 : evalOracle x (accC c) (Nat.pair 0 0) = Part.some (Nat.pair 0 0) := by
    simp [accC, evalOracle, evOC, Nat.unpaired]
   simp only [h0, Part.mem_some_iff, List.range_zero, List.foldl_nil]
   exact ⟨fun h => ⟨fun _ => 0, fun s hs => absurd hs (Nat.not_lt_zero s), h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ t iht =>
   intro st
   have hstep : evalOracle x (accC c) (Nat.pair 0 (t + 1)) =
    evalOracle x (accC c) (Nat.pair 0 t) >>= fun i =>
     (evalOracle x c t).map (fun v => acES i v) := by
    ext w
    simp [accC, evalOracle, evOEP, hcAcc, Nat.unpaired, Seq.seq,
     pfSB, Part.mem_bind_iff, Part.map_eq_map, Part.mem_map_iff,
     Encodable.encode_nat, eq_comm]
   rw [hstep, paBD, Part.mem_bind_iff]; constructor
   · rintro ⟨i, hi, hst⟩
     rcases (iht i).mp hi with ⟨vals, hvals, rfl⟩
     rw [Part.mem_map_iff] at hst
     rcases hst with ⟨vt, hvt, rfl⟩
     refine ⟨fun s => if s = t then vt else vals s, fun s hs => ?_, ?_⟩
     · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
       · simp [Nat.ne_of_lt hlt, hvals s hlt]
       · simp [hvt]
     · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
       have hfg : (List.range t).foldl
        (fun a s => acES a (if s = t then vt else vals s)) (Nat.pair 0 0) =
        (List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0) := by
        exact liFC (fun a s hs => by rw [if_neg (Nat.ne_of_lt (List.mem_range.mp hs))]) _
       simp [hfg]
   · rintro ⟨vals, hvals, rfl⟩
     refine ⟨(List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0),
      (iht _).mpr ⟨vals, fun s hs => hvals s (Nat.lt_succ_of_lt hs), rfl⟩, ?_⟩
     rw [Part.mem_map_iff, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
     exact ⟨vals t, hvals t (Nat.lt_succ_self t), rfl⟩
 have htest_eval : ∀ x n s w, w ∈ evalOracle x (testC c) (Nat.pair n s) ↔
  ∃ st ∈ evalOracle x (accC c) (Nat.pair 0 s), ∃ vs ∈ evalOracle x c s,
   w = chET n st vs := by
  intro x n s w
  change w ∈ (evalOracle x (.pair .left (.pair (.comp (accC c) (.pair .zero .right))
   (.comp c .right))) (Nat.pair n s)) >>= evalOracle x (emPC cChk) ↔ _
  rw [pfMB]
  have hpair_mem : ∀ q, q ∈ evalOracle x (.pair .left
   (.pair (.comp (accC c) (.pair .zero .right)) (.comp c .right))) (Nat.pair n s) ↔
   ∃ st ∈ evalOracle x (accC c) (Nat.pair 0 s), ∃ vs ∈ evalOracle x c s,
    q = Nat.pair n (Nat.pair st vs) := fun q => by
   simp only [evalOracle, Seq.seq, Part.map_eq_map, pfPA, pfSB,
    Part.map_some, Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff, Nat.unpair_pair]
   exact ⟨fun ⟨_, ⟨_, ⟨st, hst, rfl⟩, vs, hvs, rfl⟩, hq⟩ => ⟨st, hst, vs, hvs, hq.symm⟩,
    fun ⟨st, hst, vs, hvs, hq⟩ =>
     ⟨Nat.pair st vs, ⟨Nat.pair st, ⟨st, hst, rfl⟩, vs, hvs, rfl⟩, hq.symm⟩⟩
  have hchk_mem : ∀ q, w ∈ evalOracle x (emPC cChk) q ↔
   w = chET q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2 := fun q => by
   rw [evOEP, hcChk]; simp [Part.coe_some, Encodable.encode_nat]
  simp only [hpair_mem, hchk_mem]
  exact ⟨fun ⟨_, ⟨st, hst, vs, hvs, rfl⟩, hw⟩ =>
   ⟨st, hst, vs, hvs, by simpa [Nat.unpair_pair] using hw⟩,
   fun ⟨st, hst, vs, hvs, hw⟩ =>
    ⟨Nat.pair n (Nat.pair st vs), ⟨st, hst, vs, hvs, rfl⟩, by simp [Nat.unpair_pair, hw]⟩⟩
 have htodir_mem : ∀ x n r, r ∈ evalOracle x (toDir c) n ↔
  ∃ t, t ∈ evalOracle x (findC c) n ∧ ∃ vt ∈ evalOracle x c t, r = vt - 1 := by
  intro x n r
  change r ∈ (evalOracle x (findC c) n >>= evalOracle x c) >>= evalOracle x (emPC cSub) ↔ _
  rw [pfMB]
  have hsub_mem : ∀ vt, r ∈ evalOracle x (emPC cSub) vt ↔ r = vt - 1 := fun vt => by
   rw [evOEP, hcSub]; simp [Part.coe_some, Encodable.encode_nat]
  simp only [pfMB, hsub_mem]
  exact ⟨fun ⟨vt, ⟨t, ht, hvt⟩, hr⟩ => ⟨t, ht, vt, hvt, hr⟩,
   fun ⟨t, ht, vt, hvt, hr⟩ => ⟨vt, ⟨t, ht, hvt⟩, hr⟩⟩
 have hfind_mem : ∀ x n t, t ∈ evalOracle x (findC c) n ↔
  (0 ∈ evalOracle x (testC c) (Nat.pair n t)) ∧
   ∀ s < t, ∃ w ∈ evalOracle x (testC c) (Nat.pair n s), w ≠ 0 := by
  intro x n t
  simp only [findC, evalOracle, evOI, Seq.seq, Nat.unpaired, Part.map_eq_map,
   paBD, pfPA, Part.map_some, Part.bind_some, Nat.unpair_pair,
   add_zero, Part.mem_map_iff, exists_eq_right]
  exact Nat.mem_rfind.trans (and_congr (by simp [Part.mem_map_iff, Nat.beq_eq])
   (forall₂_congr fun s _ => by
    simp only [Part.mem_map_iff]
    exact ⟨fun ⟨w, hw, hne⟩ => ⟨w, hw, fun h0 => by simp [h0] at hne⟩,
     fun ⟨w, hw, hne⟩ => ⟨w, hw, by
      cases hc : Nat.beq w 0
      · rfl
      · exact absurd ((naBET _ _).mp hc) hne⟩⟩))
 refine ⟨?_, ?_⟩
 · intro hd x n
   rcases (htodir_mem x n (cond (f x n) 1 0)).mp (hd x n) with ⟨t, ht, vt, hvt, hsub⟩
   rcases (hfind_mem x n t).mp ht with ⟨ht0, _⟩
   rcases (htest_eval x n t 0).mp ht0 with ⟨st, hst, vt', hvt', hchk⟩
   have hvteq : vt' = vt := Part.mem_unique hvt' hvt
   rw [hvteq] at hchk; clear vt' hvt' hvteq
   have hchkT : st.unpair.2 = 0 ∧ st.unpair.1 = n ∧ (vt = 1 ∨ vt = 2) := by
    unfold chET at hchk
    split_ifs at hchk with hcond
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcond
      exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
   rcases (hacc_spec x t st).mp hst with ⟨vals, hvals, rfl⟩
   set stv := (List.range t).foldl (fun a s => acES a (vals s)) (Nat.pair 0 0)
   rcases acESF vals t with ⟨hdead, hcnt⟩
   have hall : ∀ s < t, vals s < 3 := hdead.mp hchkT.1
   have hlen : ((List.range t).filter (fun s => vals s == 1 || vals s == 2)).length = n := by
    rw [← hcnt hchkT.1]; exact hchkT.2.1
   let vals' : ℕ → ℕ := fun s => if s = t then vt else vals s
   have hvals' : ∀ s ≤ t, vals' s ∈ evalOracle x c s ∧ vals' s < 3 := by
    intro s hs
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · simp only [vals', ↓reduceIte]; exact ⟨hvt, by rcases hchkT.2.2 with rfl | rfl <;> omega⟩
    · simp only [vals', if_neg (Nat.ne_of_lt hlt)]; exact ⟨hvals s hlt, hall s hlt⟩
   have hfilt : List.filter (fun s => vals' s == 1 || vals' s == 2) (List.range t) =
    List.filter (fun s => vals s == 1 || vals s == 2) (List.range t) :=
    List.filter_congr fun s hs => by simp [vals', Nat.ne_of_lt (List.mem_range.mp hs)]
   have hnt : IsNthEmission c x n t :=
    (isNEI c x n t vals' hvals').mpr ⟨by simpa [vals'] using hchkT.2.2, hfilt ▸ hlen⟩
   have hvt_eq : vt = cond (f x n) 2 1 := by
    cases hfx : f x n <;> rw [hfx] at hsub <;> rcases hchkT.2.2 with rfl | rfl <;> simp at hsub ⊢
   exact ⟨t, hnt, fun s hs => ⟨vals s, hvals s hs, hall s hs⟩, hvt_eq ▸ hvt⟩
 · intro hf x n
   rcases hf x n with ⟨t, hnt, hemt⟩
   have hal1 := isNEA hnt
   choose vals hvals using fun s (hs : s ≤ t) => hal1 s (Nat.lt_succ_of_le hs)
   let vtot : ℕ → ℕ := fun s => if hs : s ≤ t then vals s hs else 0
   have hvtot : ∀ s ≤ t, vtot s ∈ evalOracle x c s ∧ vtot s < 3 := fun s hs => by
    simp only [vtot, dif_pos hs]; exact hvals s hs
   rcases (isNEI c x n t vtot hvtot).mp hnt with ⟨hvt12, hlen⟩
   have hvt_eq : vtot t = cond (f x n) 2 1 := Part.mem_unique (hvtot t le_rfl).1 hemt.2
   refine (htodir_mem x n _).mpr ⟨t, (hfind_mem x n t).mpr ⟨?_, ?_⟩, vtot t,
    (hvtot t le_rfl).1, by rw [hvt_eq]; cases f x n <;> rfl⟩
   · set st := (List.range t).foldl (fun a s => acES a (vtot s)) (Nat.pair 0 0)
     rcases acESF vtot t with ⟨hdead, hcnt⟩
     have hd0 : st.unpair.2 = 0 := hdead.mpr fun s hs => (hvtot s (Nat.le_of_lt hs)).2
     have hc0 : st.unpair.1 = n := (hcnt hd0).trans hlen
     refine (htest_eval x n t 0).mpr ⟨st,
      (hacc_spec x t st).mpr ⟨vtot, fun s hs => (hvtot s (Nat.le_of_lt hs)).1, rfl⟩,
      vtot t, (hvtot t le_rfl).1, ?_⟩
     unfold chET
     rcases hvt12 with h | h <;> simp [hd0, hc0, h]
   · intro s hst
     set st := (List.range s).foldl (fun a r => acES a (vtot r)) (Nat.pair 0 0)
     rcases acESF vtot s with ⟨hdead, hcnt⟩
     have hd0 : st.unpair.2 = 0 := hdead.mpr fun r hr => (hvtot r (by omega)).2
     refine ⟨1, (htest_eval x n s 1).mpr ⟨st,
      (hacc_spec x s st).mpr ⟨vtot, fun r hr => (hvtot r (by omega)).1, rfl⟩,
      vtot s, (hvtot s (Nat.le_of_lt hst)).1, ?_⟩, one_ne_zero⟩
     unfold chET
     suffices hnot : ¬(st.unpair.1 = n ∧ (vtot s = 1 ∨ vtot s = 2)) by
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcond
        exact absurd ⟨hcond.1.2, hcond.2⟩ hnot
      · rfl
     rintro ⟨hcn, hvs12⟩
     have hns : IsNthEmission c x n s := (isNEI c x n s vtot fun r hr => hvtot r (by omega)).mpr
       ⟨hvs12, (hcnt hd0).symm.trans hcn⟩
     exact Nat.ne_of_lt hst (isNEU hns hnt)

/-- Model-invariance of the effective Cantor isomorphism problem: the sequential one-way stream
index set `EffectiveCantorIso` and the direct Type-2 bit-oracle index set `DirectEffectiveCantorIso`
are one-one equivalent (mutually reducible by injective primitive recursive maps). -/
theorem effectiveCantorIso_oneOneEquiv_direct :
    OneOneReducible EffectiveCantorIso DirectEffectiveCantorIso ∧
      OneOneReducible DirectEffectiveCantorIso EffectiveCantorIso := by
 refine ⟨?_, ?_⟩
 · rcases exTDB with ⟨toDir, hinj, hprim, hiff⟩
   let g : ℕ → ℕ := fun p =>
    Nat.pair (encodeOracle (toDir (decodeOracle p.unpair.1)))
     (encodeOracle (toDir (decodeOracle p.unpair.2)))
   have hg : Primrec g := Primrec₂.natPair.comp (hprim.comp (Primrec.fst.comp Primrec.unpair))
     (hprim.comp (Primrec.snd.comp Primrec.unpair))
   have hginj : Function.Injective g := fun p₁ p₂ h => by
    have h1 := congrArg (fun z => z.unpair.1) h
    have h2 := congrArg (fun z => z.unpair.2) h
    simp only [g, Nat.unpair_pair] at h1 h2
    have d1 := congrArg encodeOracle (hinj (enOI h1))
    have d2 := congrArg encodeOracle (hinj (enOI h2))
    rw [decodeOracle_encodeOracle_bijection.2, decodeOracle_encodeOracle_bijection.2] at d1 d2
    rw [← Nat.pair_unpair p₁, ← Nat.pair_unpair p₂, d1, d2]
   refine ⟨g, hg.to_comp, hginj, fun p => ?_⟩
   simp only [EffectiveCantorIso, DirectEffectiveCantorIso, g, Nat.unpair_pair,
    decodeOracle_encodeOracle_bijection.1, DefinesCantorHomeo]
   exact exists_congr fun f₁ => exists_congr fun f₂ =>
    and_congr (hiff _ f₁).symm (and_congr_left fun _ => (hiff _ f₂).symm)
 · let g : ℕ → ℕ := fun p =>
    Nat.pair (encodeOracle (frDC (decodeOracle p.unpair.1)))
     (encodeOracle (frDC (decodeOracle p.unpair.2)))
   have hfr : Primrec (fun e : ℕ => encodeOracle (frDC (decodeOracle e))) := by
    let c₀ := encodeOracle (.comp (.prec (orC 1)
      (.comp (.prec (orC 2) (orC 3)) (.pair .zero (.comp .left .right))))
      (.pair .zero orI))
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.const c₀) Primrec.id))
     (Primrec.const 6)).of_eq fun e => by
     simp [frDC, c₀, encodeOracle, decodeOracle_encodeOracle_bijection.2]
   have hg : Primrec g := Primrec₂.natPair.comp (hfr.comp (Primrec.fst.comp Primrec.unpair))
     (hfr.comp (Primrec.snd.comp Primrec.unpair))
   have hfinj : Function.Injective frDC := fun d₁ d₂ h => by
    simp only [frDC, OracleCode.comp.injEq, true_and] at h; exact h
   have hginj : Function.Injective g := fun p₁ p₂ h => by
    have h1 := congrArg (fun z => z.unpair.1) h
    have h2 := congrArg (fun z => z.unpair.2) h
    simp only [g, Nat.unpair_pair] at h1 h2
    have d1 := congrArg encodeOracle (hfinj (enOI h1))
    have d2 := congrArg encodeOracle (hfinj (enOI h2))
    rw [decodeOracle_encodeOracle_bijection.2, decodeOracle_encodeOracle_bijection.2] at d1 d2
    rw [← Nat.pair_unpair p₁, ← Nat.pair_unpair p₂, d1, d2]
   refine ⟨g, hg.to_comp, hginj, fun p => ?_⟩
   simp only [DirectEffectiveCantorIso, EffectiveCantorIso, g, Nat.unpair_pair,
    decodeOracle_encodeOracle_bijection.1, DefinesCantorHomeo]
   exact exists_congr fun f₁ => exists_congr fun f₂ =>
    and_congr (deCMF _ f₁).symm (and_congr_left fun _ => (deCMF _ f₂).symm)

/-- The length-`m` prefix `[g 0, ..., g (m - 1)]` of a sequence `g : Nat -> Nat`. -/
def seqPrefix (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => seqPrefix g m ++ [g m]

/-- Lightface arithmetical class `Pi^0_2` of unary predicates on `Nat`. -/
def IsPi02 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × (ℕ × ℕ) → Prop,
    ComputablePred R ∧ ∀ n : ℕ, P n ↔ ∀ a : ℕ, ∃ b : ℕ, R (n, (a, b))

/-- Many-one completeness for the lightface arithmetical class `Pi^0_2`. -/
def IsPi02Complete (P : ℕ → Prop) : Prop :=
  IsPi02 P ∧ ∀ Q : ℕ → Prop, IsPi02 Q → ManyOneReducible Q P

/-- Lightface arithmetical class `Sigma^0_3` of unary predicates on `Nat`. -/
def IsSigma03 (P : ℕ → Prop) : Prop :=
  ∃ R : (ℕ × ℕ) × (ℕ × ℕ) → Prop,
    ComputablePred R ∧ ∀ n : ℕ, P n ↔ ∃ k : ℕ, ∀ a : ℕ, ∃ b : ℕ, R ((n, k), (a, b))

/-- Many-one completeness for the lightface arithmetical class `Sigma^0_3`. -/
def IsSigma03Complete (P : ℕ → Prop) : Prop :=
  IsSigma03 P ∧ ∀ Q : ℕ → Prop, IsSigma03 Q → ManyOneReducible Q P

/-- First-order arithmetical relations on `Nat`, generated from computable relations by negation and
existential quantification over `Nat` (spanning `Sigma^0_d` and `Pi^0_d` for every finite `d`). -/
inductive IsArithmeticalRel : {k : ℕ} → ((Fin k → ℕ) → Prop) → Prop
  | comp {k : ℕ} {R : List ℕ → Prop} :
      ComputablePred R → IsArithmeticalRel (fun v : Fin k → ℕ => R (List.ofFn v))
  | neg {k : ℕ} {P : (Fin k → ℕ) → Prop} :
      IsArithmeticalRel P → IsArithmeticalRel (fun v => ¬P v)
  | ex {k : ℕ} {P : (Fin (k + 1) → ℕ) → Prop} :
      IsArithmeticalRel P → IsArithmeticalRel (fun v => ∃ a : ℕ, P (Fin.cons a v))

/-- A unary predicate `P : Nat -> Prop` is arithmetical if it belongs to some finite level of the
arithmetical hierarchy. -/
def IsArithmetical (P : ℕ → Prop) : Prop :=
  IsArithmeticalRel (fun v : Fin 1 → ℕ => P (v 0))

/-- Lightface analytical class `Sigma^1_1` of predicates on `Nat` in Kleene-Rogers normal form. -/
def IsSigma11 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × List ℕ → Prop,
    ComputablePred R ∧ ∀ n : ℕ, P n ↔ ∃ g : ℕ → ℕ, ∀ m : ℕ, R (n, seqPrefix g m)

/-- Lightface co-analytic class `Pi^1_1` of predicates on `Nat` in Kleene-Rogers dual normal
form. -/
def IsPi11 (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ × List ℕ → Prop,
    ComputablePred R ∧ ∀ n : ℕ, P n ↔ ∀ g : ℕ → ℕ, ∃ m : ℕ, R (n, seqPrefix g m)

/-- Lightface hyperarithmetical class `Delta^1_1 = Sigma^1_1 cap Pi^1_1` of predicates on `Nat`. -/
def IsDelta11 (P : ℕ → Prop) : Prop :=
  IsSigma11 P ∧ IsPi11 P

/-- Many-one completeness for the lightface analytical class `Sigma^1_1`. -/
def IsSigma11Complete (P : ℕ → Prop) : Prop :=
  IsSigma11 P ∧ ∀ Q : ℕ → Prop, IsSigma11 Q → ManyOneReducible Q P

private lemma coPIB {α : Type*} [Primcodable α] {R : α → Prop} :
 ComputablePred R ↔ ∃ b : α → Bool, Computable b ∧ ∀ a, R a ↔ b a = true := by
 refine ⟨fun hR => ?_, fun ⟨b, hb, hiff⟩ => ?_⟩
 · rcases hR with ⟨_, hc⟩
   exact ⟨_, hc, fun a => by simp⟩
 · refine @Exists.intro (DecidablePred R) _ (fun a =>
     decidable_of_iff (b a = true) (hiff a).symm) ?_
   refine hb.of_eq fun a => ?_
   cases hba : b a <;> simp [hiff, hba]
private lemma prSI {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec (@Sum.inl α β) := Primrec.sumInl
private lemma prSI1 {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec (@Sum.inr α β) := Primrec.sumInr
private lemma prI {α σ : Type*} [Primcodable α] [Primcodable σ]
 {c : α → Bool} {f g : α → σ} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
 Primrec (fun a => if c a = true then f a else g a) :=
 (Primrec.cond hc hf hg).of_eq fun a => by cases c a <;> rfl
private lemma comp_if {α σ : Type*} [Primcodable α] [Primcodable σ]
 {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f) (hg : Computable g) :
 Computable (fun a => if c a = true then f a else g a) :=
 (Computable.cond hc hf hg).of_eq fun a => by cases c a <;> rfl
private lemma coLCO {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
 {f : α → List β} {g : α → σ} {h : α → β × List β → σ}
 (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
 Computable (fun a => match f a with | [] => g a | b :: l => h a (b, l)) :=
 (Computable.option_casesOn (Primrec.list_head?.to_comp.comp hf) hg (hh.comp Computable.fst
   (Computable.pair Computable.snd (Primrec.list_tail.to_comp.comp
    (hf.comp Computable.fst)))).to₂).of_eq fun a => by cases hfa : f a <;> simp [hfa]
private lemma coLF {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
 {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
 (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
 Computable (fun a => (f a).foldl (fun s b => h a (s, b)) (g a)) := by
 let stepFn : α → List β → ℕ → σ → σ := fun a l i acc =>
  Option.casesOn (l[i]?) acc (fun b => h a (acc, b))
 have hrec : Computable (fun a =>
  @Nat.rec (fun _ => σ) (g a) (stepFn a (f a)) (f a).length) :=
  Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg (Computable.option_casesOn
    (Primrec.list_getElem?.to_comp.comp (hf.comp Computable.fst)
     (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hh.comp (Computable.fst.comp Computable.fst)
     (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd)).to₂).to₂
 refine hrec.of_eq fun a => ?_
 suffices hs : ∀ l : List β, @Nat.rec (fun _ => σ) (g a) (stepFn a l) l.length =
   l.foldl (fun s b => h a (s, b)) (g a) from hs (f a)
 intro l; induction l using List.reverseRecOn with
 | nil => rfl
 | append_singleton l b ih =>
  simp only [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons,
   List.foldl_nil]
  have hpre : ∀ k ≤ l.length, @Nat.rec (fun _ => σ) (g a) (stepFn a (l ++ [b])) k =
    @Nat.rec (fun _ => σ) (g a) (stepFn a l) k := by
   intro k hk; induction k with
   | zero => rfl
   | succ k ihk =>
    dsimp only [stepFn]
    rw [ihk (Nat.le_of_succ_le hk), List.getElem?_append_left (Nat.lt_of_succ_le hk)]
  change stepFn a (l ++ [b]) l.length
   (@Nat.rec (fun _ => σ) (g a) (stepFn a (l ++ [b])) l.length) = _
  rw [hpre l.length le_rfl, ih]; simp [stepFn]
private lemma coLM {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
 {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
 Computable (fun a => (f a).map (g a)) :=
 (coLF hf (Computable.const [])
  (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
   (Primrec.list_cons.to_comp.comp (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
    (Computable.const []))).to₂).of_eq fun a => by
  induction f a using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih => simp [← ih]
private lemma coLF1 {α β : Type*} [Primcodable α] [Primcodable β]
 {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
 Computable (fun a => (f a).filter (p a)) :=
 (coLF hf (Computable.const [])
  (comp_if (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
   (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
    (Primrec.list_cons.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const [])))
   (Computable.fst.comp Computable.snd)).to₂).of_eq fun a => by
  induction f a using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
   rw [List.filter_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
   cases hp : p a b <;> simp [hp]
private lemma prLA {α β : Type*} [Primcodable α] [Primcodable β]
 {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
 Primrec (fun a => (f a).all (p a)) := by
 have hfold : Primrec (fun a => (f a).foldl (fun acc b => acc && p a b) true) :=
  Primrec.list_foldl hf (Primrec.const true) (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
    (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
 refine hfold.of_eq fun a => ?_
 suffices h : ∀ (l : List β) (init : Bool),
  l.foldl (fun acc b => acc && p a b) init = (init && l.all (p a)) by
  simpa using h (f a) true
 intro l
 induction l with
 | nil => simp
 | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
private lemma coLA {α β : Type*} [Primcodable α] [Primcodable β]
 {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
 Computable (fun a => (f a).all (p a)) := by
 have hmap : Computable (fun a => (f a).map (p a)) := coLM hf hp
 exact ((prLA Primrec.id Primrec.snd.to₂).to_comp.comp hmap).of_eq fun a => by
  simp [List.all_map]; rfl
private lemma prLA1 {α β : Type*} [Primcodable α] [Primcodable β]
 {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
 Primrec (fun a => (f a).any (p a)) := by
 refine (Primrec.not.comp (prLA hf (Primrec.not.comp hp).to₂)).of_eq fun a => ?_
 induction f a with
 | nil => rfl
 | cons x xs ih => simp [List.any_cons, List.all_cons, ← ih]
private lemma sePL (g : ℕ → ℕ) (m : ℕ) : (seqPrefix g m).length = m := by
 induction m with
 | zero => rfl
 | succ m ih => simp [seqPrefix, ih]
private lemma sePGE? (g : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
 (seqPrefix g m)[i]? = some (g i) := by
 induction m with
 | zero => omega
 | succ m ih =>
  simp only [seqPrefix]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem?_append_left (by rw [sePL]; exact hlt)]
    exact ih hlt
  · rw [List.getElem?_append_right (by rw [sePL])]
    simp [sePL]
private lemma sePT (g : ℕ → ℕ) {k m : ℕ} (hk : k ≤ m) :
 (seqPrefix g m).take k = seqPrefix g k := by
 refine List.ext_getElem? fun i => ?_
 rw [List.getElem?_take]
 by_cases hi : i < k
 · simp [hi, sePGE? g hi, sePGE? g (Nat.lt_of_lt_of_le hi hk)]
 · rw [if_neg hi, eq_comm]; exact List.getElem?_eq_none (by rw [sePL]; omega)
private lemma sePM (g : ℕ → ℕ) (f : ℕ → ℕ) (m : ℕ) :
 (seqPrefix g m).map f = seqPrefix (fun i => f (g i)) m := by
 induction m with
 | zero => rfl
 | succ m ih => simp [seqPrefix, ih]
private lemma isP1I (P : ℕ → Prop) :
 IsPi11 P ↔ IsSigma11 (fun n => ¬P n) := by
 refine ⟨fun ⟨R, hR, hiff⟩ => ?_, fun ⟨R, hR, hiff⟩ => ?_⟩
 · rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
   refine ⟨fun q => (!b q) = true,
    coPIB.mpr ⟨fun q => !b q, Primrec.not.to_comp.comp hb, fun _ => Iff.rfl⟩,
    fun n => ?_⟩
   simp only [hiff n, hbiff, not_forall, not_exists, Bool.not_eq_true, Bool.not_eq_true']
 · rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
   refine ⟨fun q => (!b q) = true,
    coPIB.mpr ⟨fun q => !b q, Primrec.not.to_comp.comp hb, fun _ => Iff.rfl⟩,
    fun n => ?_⟩
   have hne : (¬P n) ↔ ∃ g : ℕ → ℕ, ∀ m : ℕ, b (n, seqPrefix g m) = true := by
    simpa only [hbiff] using hiff n
   rw [← not_not (a := P n), hne]
   simp only [not_exists, not_forall, Bool.not_eq_true, Bool.not_eq_true']
private lemma isP1O {P Q : ℕ → Prop} (hred : ManyOneReducible Q P)
 (hP : IsPi11 P) : IsPi11 Q := by
 rcases hred with ⟨f, hf, hiff⟩
 rcases hP with ⟨R, hR, hRP⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 refine ⟨fun q => b (f q.1, q.2) = true, coPIB.mpr ⟨fun q => b (f q.1, q.2),
   hb.comp (Computable.pair (hf.comp Computable.fst) Computable.snd), fun _ => Iff.rfl⟩,
  fun n => by simp only [hiff n, hRP (f n), hbiff]⟩
private lemma isP0A {P₁ P₂ : ℕ → Prop} (h₁ : IsPi02 P₁) (h₂ : IsPi02 P₂) :
 IsPi02 (fun n => P₁ n ∧ P₂ n) := by
 rcases h₁ with ⟨R₁, hR₁, hiff₁⟩
 rcases h₂ with ⟨R₂, hR₂, hiff₂⟩
 rcases coPIB.mp hR₁ with ⟨b₁, hb₁, hb₁iff⟩
 rcases coPIB.mp hR₂ with ⟨b₂, hb₂, hb₂iff⟩
 let b : ℕ × (ℕ × ℕ) → Bool := fun q =>
  if Nat.beq q.2.1.unpair.1 0 then b₁ (q.1, (q.2.1.unpair.2, q.2.2))
  else b₂ (q.1, (q.2.1.unpair.2, q.2.2))
 have hb : Computable b := by
  have ha0 : Computable (fun q : ℕ × (ℕ × ℕ) => q.2.1) := Computable.fst.comp Computable.snd
  have ha1 := (Primrec.fst.comp Primrec.unpair).to_comp.comp ha0
  have ha2 := (Primrec.snd.comp Primrec.unpair).to_comp.comp ha0
  have harg := Computable.pair Computable.fst
   (Computable.pair ha2 (Computable.snd.comp Computable.snd))
  exact comp_if (prNB.to_comp.comp ha1 (Computable.const 0)) (hb₁.comp harg) (hb₂.comp harg)
 refine ⟨fun q => b q = true, coPIB.mpr ⟨b, hb, fun _ => Iff.rfl⟩, fun n => ?_⟩
 dsimp only; rw [hiff₁ n, hiff₂ n]
 refine ⟨fun ⟨hp₁, hp₂⟩ a => ?_, fun h => ⟨fun a => ?_, fun a => ?_⟩⟩
 · cases hc : Nat.beq a.unpair.1 0
   · rcases hp₂ a.unpair.2 with ⟨w, hw⟩
     exact ⟨w, by dsimp only [b]; rw [hc]; simpa using (hb₂iff _).mp hw⟩
   · rcases hp₁ a.unpair.2 with ⟨w, hw⟩
     exact ⟨w, by dsimp only [b]; rw [hc]; simpa using (hb₁iff _).mp hw⟩
 · rcases h (Nat.pair 0 a) with ⟨w, hw⟩
   exact ⟨w, (hb₁iff _).mpr (by simpa [b] using hw)⟩
 · rcases h (Nat.pair 1 a) with ⟨w, hw⟩
   exact ⟨w, (hb₂iff _).mpr (by simpa [b] using hw)⟩
private lemma isS1O {P : ℕ → Prop} (hP : ComputablePred P) :
 IsSigma11 P := by
 rcases coPIB.mp hP with ⟨b, hb, hbiff⟩
 refine ⟨fun q => b q.1 = true,
  coPIB.mpr ⟨fun q => b q.1, hb.comp Computable.fst, fun _ => Iff.rfl⟩,
  fun n => by simp [hbiff n]⟩
private lemma isS1O1 {P : ℕ → Prop} (hP : IsPi02 P) : IsSigma11 P := by
 rcases hP with ⟨R, hR, hiff⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 let chk : ℕ × List ℕ → Bool := fun q =>
  (List.range q.2.length).all fun a => b (q.1, (a, (q.2[a]?).getD 0))
 have hchk : Computable chk := by
  refine coLA
   (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)) ?_
  have hval : Computable (fun p : (ℕ × List ℕ) × ℕ => (p.1.2[p.2]?).getD 0) :=
   Computable.option_getD
    (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    (Computable.const 0)
  exact (hb.comp (Computable.pair (Computable.fst.comp Computable.fst)
   (Computable.pair Computable.snd hval))).to₂
 refine ⟨fun q => chk q = true, coPIB.mpr ⟨chk, hchk, fun _ => Iff.rfl⟩, fun n => ?_⟩
 rw [hiff n]
 refine ⟨fun h => ?_, fun ⟨g, hg⟩ a => ?_⟩
 · choose g hg using h
   refine ⟨g, fun m => List.all_eq_true.mpr fun a ha => ?_⟩
   rw [List.mem_range, sePL] at ha; simp [sePGE? g ha, (hbiff _).mp (hg a)]
 · have hm := List.all_eq_true.mp (hg (a + 1)) a
    (by rw [List.mem_range, sePL]; exact Nat.lt_succ_self a)
   rw [sePGE? g (Nat.lt_succ_self a), Option.getD_some] at hm; exact ⟨g a, (hbiff _).mpr hm⟩
private lemma isS1A {P₁ P₂ : ℕ → Prop} (h₁ : IsSigma11 P₁) (h₂ : IsSigma11 P₂) :
 IsSigma11 (fun n => P₁ n ∧ P₂ n) := by
 rcases h₁ with ⟨R₁, hR₁, hiff₁⟩
 rcases h₂ with ⟨R₂, hR₂, hiff₂⟩
 rcases coPIB.mp hR₁ with ⟨b₁, hb₁, hb₁iff⟩
 rcases coPIB.mp hR₂ with ⟨b₂, hb₂, hb₂iff⟩
 let b : ℕ × List ℕ → Bool := fun q =>
  b₁ (q.1, q.2.map (fun z => z.unpair.1)) && b₂ (q.1, q.2.map (fun z => z.unpair.2))
 have hm1 : Primrec (fun q : ℕ × List ℕ => q.2.map (fun z => z.unpair.1)) :=
  Primrec.list_map Primrec.snd ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to₂
 have hm2 : Primrec (fun q : ℕ × List ℕ => q.2.map (fun z => z.unpair.2)) :=
  Primrec.list_map Primrec.snd ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to₂
 have hb : Computable b := Primrec.and.to_comp.comp
  (hb₁.comp (Computable.pair Computable.fst hm1.to_comp))
  (hb₂.comp (Computable.pair Computable.fst hm2.to_comp))
 refine ⟨fun q => b q = true, coPIB.mpr ⟨b, hb, fun _ => Iff.rfl⟩, fun n => ?_⟩
 simp only [hiff₁ n, hiff₂ n, b, Bool.and_eq_true, ← hb₁iff, ← hb₂iff, sePM]
 refine ⟨fun ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ => ⟨fun i => Nat.pair (g₁ i) (g₂ i), fun m => ?_⟩,
  fun ⟨g, hg⟩ => ⟨⟨fun i => (g i).unpair.1, fun m => (hg m).1⟩,
   ⟨fun i => (g i).unpair.2, fun m => (hg m).2⟩⟩⟩
 simp [hg₁ m, hg₂ m]
private lemma isS1O2 {P₁ P₂ : ℕ → Prop} (h₁ : IsSigma11 P₁) (h₂ : IsSigma11 P₂) :
 IsSigma11 (fun n => P₁ n ∨ P₂ n) := by
 rcases h₁ with ⟨R₁, hR₁, hiff₁⟩
 rcases h₂ with ⟨R₂, hR₂, hiff₂⟩
 rcases coPIB.mp hR₁ with ⟨b₁, hb₁, hb₁iff⟩
 rcases coPIB.mp hR₂ with ⟨b₂, hb₂, hb₂iff⟩
 let b : ℕ × List ℕ → Bool := fun q =>
  match q.2 with
  | [] => true
  | tag :: rest => if Nat.beq tag 0 then b₁ (q.1, rest) else b₂ (q.1, rest)
 have hb : Computable b := (coLCO (Computable.snd (α := ℕ) (β := List ℕ)) (Computable.const true)
   (comp_if (prNB.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 0))
    (hb₁.comp (Computable.pair (Computable.fst.comp Computable.fst)
     (Computable.snd.comp Computable.snd)))
    (hb₂.comp (Computable.pair (Computable.fst.comp Computable.fst)
     (Computable.snd.comp Computable.snd)))).to₂).of_eq fun ⟨_, l⟩ => by cases l <;> rfl
 refine ⟨fun q => b q = true, coPIB.mpr ⟨b, hb, fun _ => Iff.rfl⟩, fun n => ?_⟩
 have hcons : ∀ (tag : ℕ) (g : ℕ → ℕ) (m : ℕ),
  seqPrefix (fun i => match i with | 0 => tag | j + 1 => g j) (m + 1) =
   tag :: seqPrefix g m := by
  intro tag g m
  induction m with
  | zero => rfl
  | succ m ih => rw [seqPrefix, ih, List.cons_append]; rfl
 dsimp only; rw [hiff₁ n, hiff₂ n]; constructor
 · rintro (⟨g, hg⟩ | ⟨g, hg⟩)
   · refine ⟨fun i => match i with | 0 => 0 | j + 1 => g j, fun m => ?_⟩
     cases m with
     | zero => rfl
     | succ m => simp [b, hcons, (hb₁iff _).mp (hg m)]
   · refine ⟨fun i => match i with | 0 => 1 | j + 1 => g j, fun m => ?_⟩
     cases m with
     | zero => rfl
     | succ m => simp [b, hcons, (hb₂iff _).mp (hg m)]
 · rintro ⟨g, hg⟩
   have hshift : ∀ m, seqPrefix g (m + 1) = g 0 :: seqPrefix (fun j => g (j + 1)) m := by
    intro m
    rw [← hcons (g 0) (fun j => g (j + 1)) m]
    congr 1; funext i; cases i <;> rfl
   cases hc : Nat.beq (g 0) 0
   · refine Or.inr ⟨fun j => g (j + 1), fun m => (hb₂iff _).mpr ?_⟩
     have := hg (m + 1); simp only [b, hshift m, hc] at this; simpa using this
   · refine Or.inl ⟨fun j => g (j + 1), fun m => (hb₁iff _).mpr ?_⟩
     have := hg (m + 1); simp only [b, hshift m, hc] at this; simpa using this
private lemma isS1E {P : ℕ → ℕ → Prop} (hP : IsSigma11 (fun p : ℕ => P p.unpair.1 p.unpair.2)) :
 IsSigma11 (fun n : ℕ => ∃ k : ℕ, P n k) := by
 rcases hP with ⟨R, hR, hiff⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 let chk : ℕ × List ℕ → Bool := fun q =>
  match q.2 with
  | [] => true
  | k :: rest => b (Nat.pair q.1 k, rest)
 have hchk : Computable chk :=
  (coLCO (Computable.snd (α := ℕ) (β := List ℕ)) (Computable.const true) (hb.comp (Computable.pair
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
     (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd))).to₂).of_eq fun ⟨_, l⟩ => by cases l <;> rfl
 refine ⟨fun q => chk q = true, coPIB.mpr ⟨chk, hchk, fun _ => Iff.rfl⟩, fun n => ?_⟩
 have hcons : ∀ (k : ℕ) (g : ℕ → ℕ) (m : ℕ),
  seqPrefix (fun i => match i with | 0 => k | j + 1 => g j) (m + 1) =
   k :: seqPrefix g m := by
  intro k g m
  induction m with
  | zero => rfl
  | succ m ih => rw [seqPrefix, ih, List.cons_append]; rfl
 constructor
 · rintro ⟨k, hk⟩
   have hk' := (hiff (Nat.pair n k)).mp (by simpa using hk)
   rcases hk' with ⟨g, hg⟩
   refine ⟨fun i => match i with | 0 => k | j + 1 => g j, fun m => ?_⟩
   cases m with
   | zero => rfl
   | succ m => simp [chk, hcons, (hbiff _).mp (hg m)]
 · rintro ⟨g, hg⟩
   have hshift : ∀ m, seqPrefix g (m + 1) = g 0 :: seqPrefix (fun j => g (j + 1)) m := by
    intro m
    rw [← hcons (g 0) (fun j => g (j + 1)) m]
    congr 1; funext i; cases i <;> rfl
   refine ⟨g 0, ?_⟩
   have := (hiff (Nat.pair n (g 0))).mpr ⟨fun j => g (j + 1), fun m => (hbiff _).mpr
    (by have := hg (m + 1); simpa [chk, hshift m] using this)⟩
   simpa using this
private lemma isS1F {P : ℕ → ℕ → Prop} (hP : IsSigma11 (fun p : ℕ => P p.unpair.1 p.unpair.2)) :
 IsSigma11 (fun n : ℕ => ∀ k : ℕ, P n k) := by
 rcases hP with ⟨R, hR, hiff⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 let chk : ℕ × List ℕ → Bool := fun q =>
  let L := q.2.length
  (List.range L).all fun km =>
   let k := km.unpair.1
   let m := km.unpair.2
   if ((List.range m).all fun i => Nat.blt (Nat.pair k i) L) then
    b (Nat.pair q.1 k, (List.range m).map fun i => (q.2[Nat.pair k i]?).getD 0)
   else true
 have hchk : Computable chk := by
  have hL : Primrec (fun q : ℕ × List ℕ => q.2.length) := Primrec.list_length.comp Primrec.snd
  refine coLA (Primrec.list_range.comp hL).to_comp ?_
  have hk : Primrec (fun s : (ℕ × List ℕ) × ℕ => s.2.unpair.1) :=
   (Primrec.fst.comp Primrec.unpair).comp Primrec.snd
  have hm : Primrec (fun s : (ℕ × List ℕ) × ℕ => s.2.unpair.2) :=
   (Primrec.snd.comp Primrec.unpair).comp Primrec.snd
  have hcond : Primrec (fun s : (ℕ × List ℕ) × ℕ =>
   (List.range s.2.unpair.2).all fun i => Nat.blt (Nat.pair s.2.unpair.1 i) s.1.2.length) :=
   prLA (Primrec.list_range.comp hm)
    (prNB1.comp (Primrec₂.natPair.comp (hk.comp Primrec.fst) Primrec.snd)
     ((hL.comp Primrec.fst).comp Primrec.fst)).to₂
  have hsub : Primrec (fun s : (ℕ × List ℕ) × ℕ =>
   (List.range s.2.unpair.2).map fun i => (s.1.2[Nat.pair s.2.unpair.1 i]?).getD 0) :=
   Primrec.list_map (Primrec.list_range.comp hm) (Primrec.option_getD.comp
     (Primrec.list_getElem?.comp ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
      (Primrec₂.natPair.comp (hk.comp Primrec.fst) Primrec.snd))
     (Primrec.const 0)).to₂
  exact (comp_if hcond.to_comp (hb.comp (Computable.pair
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst) hk.to_comp)
    hsub.to_comp))
   (Computable.const true)).to₂
 refine ⟨fun q => chk q = true, coPIB.mpr ⟨chk, hchk, fun _ => Iff.rfl⟩, fun n => ?_⟩
 constructor
 · intro hall
   have hall' : ∀ k, ∃ g : ℕ → ℕ, ∀ m, b (Nat.pair n k, seqPrefix g m) = true := fun k => by
    rcases (hiff (Nat.pair n k)).mp (by simpa using hall k) with ⟨g, hg⟩
    exact ⟨g, fun m => (hbiff _).mp (hg m)⟩
   choose G hG using hall'
   refine ⟨fun idx => G idx.unpair.1 idx.unpair.2, fun L => List.all_eq_true.mpr fun km _ => ?_⟩
   by_cases hc : ((List.range km.unpair.2).all fun i =>
    Nat.blt (Nat.pair km.unpair.1 i) (seqPrefix (fun idx => G idx.unpair.1 idx.unpair.2)
     L).length) = true
   · simp only [hc, ↓reduceIte]
     have hmap : ((List.range km.unpair.2).map fun i =>
      ((seqPrefix (fun idx => G idx.unpair.1 idx.unpair.2) L)[Nat.pair km.unpair.1 i]?).getD
       0) = seqPrefix (G km.unpair.1) km.unpair.2 := by
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < km.unpair.2
      · have hlt : Nat.pair km.unpair.1 i < L := by
         have := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
         rw [sePL] at this; exact (naBET1 _ _).mp this
        simp [List.getElem?_range hi, sePGE? _ hlt, sePGE? _ hi]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [sePL]; omega)]
     rw [hmap]; exact hG km.unpair.1 km.unpair.2
   · simp [hc]
 · rintro ⟨g, hg⟩ k
   suffices hs : P (Nat.pair n k).unpair.1 (Nat.pair n k).unpair.2 by simpa using hs
   refine (hiff (Nat.pair n k)).mpr ⟨fun i => g (Nat.pair k i), fun m => (hbiff _).mpr ?_⟩
   let L := max (Nat.pair k m + 1) (Nat.pair k m + 1)
   have hbound : ∀ i < m, Nat.pair k i < Nat.pair k m + 1 := fun i hi =>
    Nat.lt_succ_of_le (Nat.le_of_lt (Nat.pair_lt_pair_right k hi))
   let LL := Nat.pair k (m + 1) + 1
   have hkm : Nat.pair k m < LL :=
    Nat.lt_succ_of_le (Nat.le_of_lt (Nat.pair_lt_pair_right k (Nat.lt_succ_self m)))
   have hbi : ∀ i < m, Nat.pair k i < LL := fun i hi =>
    Nat.lt_succ_of_le (le_trans (le_of_lt (Nat.pair_lt_pair_right k hi))
     (le_of_lt (Nat.pair_lt_pair_right k (Nat.lt_succ_self m))))
   have hinst := List.all_eq_true.mp (hg LL) (Nat.pair k m)
    (by rw [List.mem_range, sePL]; exact hkm)
   have hcond : ((List.range m).all fun i =>
    Nat.blt (Nat.pair k i) (seqPrefix g LL).length) = true :=
    List.all_eq_true.mpr fun i hi => by rw [sePL, naBET1]; exact hbi i (List.mem_range.mp hi)
   simp only [Nat.unpair_pair, hcond, ↓reduceIte] at hinst
   have hmap : ((List.range m).map fun i => ((seqPrefix g LL)[Nat.pair k i]?).getD 0) =
    seqPrefix (fun i => g (Nat.pair k i)) m := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < m
    · simp [List.getElem?_range hi, sePGE? g (hbi i hi), sePGE? _ hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [sePL]; omega)]
   rwa [hmap] at hinst
private lemma isS1O3 {P : ℕ → Prop} {f : (ℕ × List ℕ) × (ℕ × ℕ) → Bool} (hf : Computable f)
 (hiff : ∀ n : ℕ, P n ↔ ∃ h : ℕ → ℕ, ∀ a : ℕ, ∃ b : ℕ, f ((n, seqPrefix h b), (a, b)) = true) :
 IsSigma11 P := by
 let chk : ℕ × List ℕ → Bool := fun q =>
  let L := q.2.length
  (List.range L).all fun a =>
   let b := ((q.2[a]?).getD 0).unpair.2
   if Nat.blt L b then true
   else f ((q.1, (q.2.take b).map fun z => z.unpair.1), (a, b))
 have hchk : Computable chk := by
  have hL : Primrec (fun q : ℕ × List ℕ => q.2.length) := Primrec.list_length.comp Primrec.snd
  refine coLA (Primrec.list_range.comp hL).to_comp ?_
  have hlist : Primrec (fun s : (ℕ × List ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun s : (ℕ × List ℕ) × ℕ => ((s.1.2[s.2]?).getD 0).unpair.2) :=
   (Primrec.snd.comp Primrec.unpair).comp
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hlist Primrec.snd) (Primrec.const 0))
  have hcond : Primrec (fun s : (ℕ × List ℕ) × ℕ =>
   Nat.blt s.1.2.length ((s.1.2[s.2]?).getD 0).unpair.2) :=
   prNB1.comp (hL.comp Primrec.fst) hb
  have hpref : Primrec (fun s : (ℕ × List ℕ) × ℕ =>
   (s.1.2.take ((s.1.2[s.2]?).getD 0).unpair.2).map fun z => z.unpair.1) :=
   Primrec.list_map (Primrec.list_take.comp hb hlist)
    ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to₂
  exact (comp_if hcond.to_comp (Computable.const true) (hf.comp (Computable.pair
    (Computable.pair (Computable.fst.comp Computable.fst) hpref.to_comp)
    (Computable.pair Computable.snd hb.to_comp)))).to₂
 refine ⟨fun q => chk q = true, coPIB.mpr ⟨chk, hchk, fun _ => Iff.rfl⟩, fun n => ?_⟩
 rw [hiff n]; constructor
 · rintro ⟨h, hall⟩
   choose s hs using hall
   refine ⟨fun i => Nat.pair (h i) (s i), fun L => List.all_eq_true.mpr fun a ha => ?_⟩
   rw [List.mem_range, sePL] at ha
   simp only [sePL, sePGE? _ ha, Option.getD_some, Nat.unpair_pair]
   cases hlt : Nat.blt L (s a)
   · have hle : s a ≤ L := by
      by_contra hnot
      have := (naBET1 L (s a)).mpr (by omega)
      rw [this] at hlt; cases hlt
     simp only [Bool.false_eq_true, ↓reduceIte, sePT _ hle, sePM, Nat.unpair_pair]; exact hs a
   · rfl
 · rintro ⟨g, hg⟩
   refine ⟨fun i => (g i).unpair.1, fun a => ?_⟩
   let b := (g a).unpair.2
   let L := max (a + 1) b
   have haL : a < L := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _)
   have hbL : b ≤ L := le_max_right _ _
   have hinst := List.all_eq_true.mp (hg L) a (by rw [List.mem_range, sePL]; exact haL)
   have hnlt : Nat.blt L b = false := by
    cases h : Nat.blt L b; · rfl
    have := (naBET1 L b).mp h; omega
   simp only [sePL, sePGE? g haL, Option.getD_some] at hinst
   change (if Nat.blt L b = true then true else _) = true at hinst
   rw [if_neg (by simp [hnlt]), sePT g hbL, sePM g (fun z => z.unpair.1)] at hinst
   exact ⟨b, hinst⟩
private def deV : ∀ k : ℕ, ℕ → Fin k → ℕ
 | 0, _, i => i.elim0
 | k + 1, e, i => Fin.cases e.unpair.1 (deV k e.unpair.2) i
private def enV : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
 | 0, _ => 0
 | _ + 1, v => Nat.pair (v 0) (enV (Fin.tail v))
private lemma deVEV : ∀ {k : ℕ} (v : Fin k → ℕ), deV k (enV v) = v
 | 0, v => funext fun i => i.elim0
 | _ + 1, v => by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [deV, enV]
  · intro j; simp [deV, enV, deVEV (Fin.tail v), Fin.tail]
private lemma prLOF : ∀ k : ℕ, Primrec (fun e : ℕ => List.ofFn (deV k e))
 | 0 => Primrec.const []
 | k + 1 =>
  (Primrec.list_cons.comp (Primrec.fst.comp Primrec.unpair)
   ((prLOF k).comp (Primrec.snd.comp Primrec.unpair))).of_eq fun e => by
   simp [List.ofFn_succ, deV]
private lemma isD1O : ∀ {k : ℕ} {P : (Fin k → ℕ) → Prop},
  IsArithmeticalRel P → IsDelta11 (fun e : ℕ => P (deV k e))
 | k, _, .comp hR => by
  rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
  have hc : Computable (fun e : ℕ => b (List.ofFn (deV k e))) := hb.comp (prLOF k).to_comp
  refine ⟨isS1O (coPIB.mpr ⟨_, hc, fun e => hbiff _⟩), (isP1I _).mpr (isS1O
    (coPIB.mpr ⟨_, Primrec.not.to_comp.comp hc, fun e => by simp [hbiff]⟩))⟩
 | _, _, .neg hP => by
  rcases isD1O hP with ⟨hs, hp⟩
  refine ⟨(isP1I _).mp hp, (isP1I _).mpr ?_⟩
  simpa only [not_not] using hs
 | k, _, @IsArithmeticalRel.ex _ Q hP => by
  rcases isD1O hP with ⟨hs, hp⟩
  have hswap : ∀ (e a : ℕ), Fin.cons a (deV k e) = deV (k + 1) (Nat.pair a e) := by
   intro e a; funext i; refine Fin.cases ?_ ?_ i <;> simp [deV]
  have hflip : ∀ {Q : ℕ → Prop}, IsSigma11 Q →
   IsSigma11 (fun p : ℕ => Q (Nat.pair p.unpair.2 p.unpair.1)) := by
   rintro Q ⟨R, hR, hRQ⟩
   rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
   have hsw : Primrec (fun n : ℕ => Nat.pair n.unpair.2 n.unpair.1) :=
    Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair)
   exact ⟨fun q => b (Nat.pair q.1.unpair.2 q.1.unpair.1, q.2) = true,
    coPIB.mpr ⟨_, hb.comp (Computable.pair
     (hsw.to_comp.comp Computable.fst) Computable.snd), fun _ => Iff.rfl⟩,
    fun p => by simp only [hRQ, hbiff]⟩
  have hs' : IsSigma11 (fun e : ℕ => ∃ a : ℕ, Q (Fin.cons a (deV k e))) := by
   have := isS1E (P := fun e a => Q (deV (k + 1) (Nat.pair a e))) (hflip hs)
   simpa only [hswap] using this
  have hp' : IsSigma11 (fun e : ℕ => ¬∃ a : ℕ, Q (Fin.cons a (deV k e))) := by
   have := isS1F (P := fun e a => ¬Q (deV (k + 1) (Nat.pair a e))) (hflip ((isP1I _).mp hp))
   simpa only [not_exists, hswap] using this
  exact ⟨hs', (isP1I _).mpr hp'⟩
private lemma isD1O1 {P : ℕ → Prop} (hP : IsArithmetical P) :
 IsDelta11 P := by
 rcases isD1O hP with ⟨hs, hp⟩
 have hred : ManyOneReducible P (fun e : ℕ => P (deV 1 e 0)) :=
  ⟨fun n => Nat.pair n 0, (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp,
   fun n => by simp [deV]⟩
 have hredN : ManyOneReducible (fun n => ¬P n) (fun e : ℕ => ¬P (deV 1 e 0)) :=
  ⟨fun n => Nat.pair n 0, (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp,
   fun n => by simp [deV]⟩
 refine ⟨?_, isP1O hred hp⟩
 have hs' : IsSigma11 (fun e : ℕ => ¬¬P (deV 1 e 0)) := by simpa only [not_not] using hs
 have := isP1O hredN ((isP1I _).mpr hs')
 have hnn := (isP1I _).mp this
 simpa only [not_not] using hnn

/-- Diagonal hierarchy separation: no `Sigma^1_1`-complete predicate on `Nat` belongs to
`Pi^1_1`, to the hyperarithmetical class `Delta^1_1`, or to any finite level of the arithmetical
hierarchy. -/
theorem hierarchy_separation_of_isSigma11Complete {P : ℕ → Prop} (hP : IsSigma11Complete P) :
    ¬IsPi11 P ∧ ¬IsDelta11 P ∧ ¬IsArithmetical P := by
 let U : ℕ → Prop := fun e =>
  ∃ h : ℕ → ℕ, ∀ m : ℕ, ∃ k : ℕ, Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e)
    (Encodable.encode (e, seqPrefix h m)) = some 0
 have hU : IsSigma11 U := by
  let f : (ℕ × List ℕ) × (ℕ × ℕ) → Bool := fun q =>
   if Nat.blt q.2.2 q.2.1 then false
   else
    match Nat.Partrec.Code.evaln q.2.2 (Nat.Partrec.Code.ofNatCode q.1.1)
     (Encodable.encode (q.1.1, q.1.2.take q.2.1)) with
    | some 0 => true
    | _ => false
  have hofNat : Primrec Nat.Partrec.Code.ofNatCode := by
   rw [← Nat.Partrec.Code.ofNatCode_eq]; exact Primrec.ofNat Nat.Partrec.Code
  have hev : Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
   Nat.Partrec.Code.evaln q.2.2 (Nat.Partrec.Code.ofNatCode q.1.1)
    (Encodable.encode (q.1.1, q.1.2.take q.2.1))) :=
   Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.snd)
      (hofNat.comp (Primrec.fst.comp Primrec.fst)))
     (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))))
  have hinner : Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
   match Nat.Partrec.Code.evaln q.2.2 (Nat.Partrec.Code.ofNatCode q.1.1)
    (Encodable.encode (q.1.1, q.1.2.take q.2.1)) with
   | some 0 => true
   | _ => false) :=
   (Primrec.option_casesOn hev (Primrec.const false)
    (prNB.comp Primrec.snd (Primrec.const 0)).to₂).of_eq fun q => by
    cases Nat.Partrec.Code.evaln q.2.2 (Nat.Partrec.Code.ofNatCode q.1.1)
     (Encodable.encode (q.1.1, q.1.2.take q.2.1)) with
    | none => rfl
    | some v => cases v <;> rfl
  have hf : Primrec f := prI (prNB1.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.fst.comp Primrec.snd)) (Primrec.const false) hinner
  refine isS1O3 hf.to_comp fun e => ?_
  simp only [U, f]
  refine exists_congr fun h => forall_congr' fun m => ⟨fun ⟨k, hk⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
  · refine ⟨max m k, ?_⟩
    have hnlt : Nat.blt (max m k) m = false := by
     cases hc : Nat.blt (max m k) m; · rfl
     have := (naBET1 _ _).mp hc
     have : m ≤ max m k := le_max_left m k
     omega
    rw [hnlt, if_neg Bool.false_ne_true, sePT h (le_max_left m k),
     Nat.Partrec.Code.evaln_mono (le_max_right m k) hk]
    rfl
  · cases hc : Nat.blt b m
    · have hmb : m ≤ b := by
       by_contra hnot
       rw [(naBET1 b m).mpr (by omega)] at hc; cases hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, sePT h hmb] at hb
      refine ⟨b, ?_⟩
      cases hres : Nat.Partrec.Code.evaln b (Nat.Partrec.Code.ofNatCode e)
       (Encodable.encode (e, seqPrefix h m)) with
      | none => rw [hres] at hb; cases hb
      | some v => cases v with
       | zero => rfl
       | succ v => rw [hres] at hb; cases hb
    · simp [hc] at hb
 have hnotPiU : ¬IsPi11 U := by
  intro hpi
  rcases (isP1I U).mp hpi with ⟨R, hR, hRU⟩
  rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
  have hpart : Nat.Partrec (fun z : ℕ =>
   Part.some (match Encodable.decode (α := ℕ × List ℕ) z with
    | some q => cond (b q) 0 1
    | none => 1)) := by
   have htot : Computable (fun z : ℕ =>
    match Encodable.decode (α := ℕ × List ℕ) z with
    | some q => cond (b q) 0 1
    | none => 1) :=
    (Computable.option_casesOn Primrec.decode.to_comp (Computable.const 1)
     (Computable.cond (hb.comp Computable.snd) (Computable.const 0)
      (Computable.const 1)).to₂).of_eq fun z => by
     cases Encodable.decode (α := ℕ × List ℕ) z <;> rfl
   exact Partrec.nat_iff.mp htot.partrec
  rcases Nat.Partrec.Code.exists_code.mp hpart with ⟨c, hc⟩
  let e := Encodable.encode c
  have hdec : Nat.Partrec.Code.ofNatCode e = c := by
   rw [← Nat.Partrec.Code.ofNatCode_eq]; exact Denumerable.ofNat_encode c
  have hiff_self : U e ↔ ¬U e := by
   have hRUe : ¬U e ↔ _ := hRU e; rw [hRUe]
   have hev : ∀ (h : ℕ → ℕ) (m : ℕ),
    (∃ k, Nat.Partrec.Code.evaln k c (Encodable.encode (e, seqPrefix h m)) =
     some 0) ↔ b (e, seqPrefix h m) = true := fun h m => by
    have hmem : 0 ∈ c.eval (Encodable.encode (e, seqPrefix h m)) ↔
     ∃ k, Nat.Partrec.Code.evaln k c (Encodable.encode (e, seqPrefix h m)) =
      some 0 := Nat.Partrec.Code.evaln_complete
    rw [← hmem, hc]; dsimp only; rw [Encodable.encodek]
    cases hb0 : b (e, seqPrefix h m) <;> simp [hb0, cond]
   simp only [U, hdec, hev, hbiff]
  exact not_iff_self hiff_self.symm
 have hnotPi : ¬IsPi11 P := fun hpi => hnotPiU (isP1O (hP.2 U hU) hpi)
 exact ⟨hnotPi, fun hd => hnotPi hd.2, fun ha => hnotPi (isD1O1 ha).2⟩

private def alBL : ℕ → List (List Bool)
 | 0 => [[]]
 | k + 1 => (alBL k).flatMap fun u => [u ++ [false], u ++ [true]]
private def paBL (u : List Bool) (i : ℕ) : Bool := (u[i]?).getD false
private lemma meABL : ∀ {k : ℕ} {u : List Bool}, u ∈ alBL k ↔ u.length = k
 | 0, u => by simp [alBL, List.length_eq_zero_iff]
 | k + 1, u => by
  simp only [alBL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]; constructor
  · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [meABL.mp hv]
  · intro hu
    have hne : u ≠ [] := by intro h; simp [h] at hu
    refine ⟨u.dropLast, meABL.mpr (by simp [hu]), ?_⟩
    have hsp := (List.dropLast_append_getLast hne).symm
    cases hlast : u.getLast hne <;> rw [hlast] at hsp
    · exact Or.inl hsp
    · exact Or.inr hsp
private lemma prABL : Primrec alBL := by
 have hprev : Primrec (fun s : ℕ × (ℕ × List (List Bool)) => s.2.2) := Primrec.snd.comp Primrec.snd
 have hpairL : Primrec₂ (fun (_ : ℕ × (ℕ × List (List Bool))) (u : List Bool) =>
  [u ++ [false], u ++ [true]]) :=
  (Primrec.list_cons.comp (Primrec.list_append.comp Primrec.snd (Primrec.const [false]))
   (Primrec.list_cons.comp (Primrec.list_append.comp Primrec.snd (Primrec.const [true]))
    (Primrec.const []))).to₂
 exact (Primrec.nat_rec' Primrec.id (Primrec.const ([[]] : List (List Bool)))
  (Primrec.list_flatten.comp (Primrec.list_map hprev hpairL)).to₂).of_eq fun k => by
  induction k with
  | zero => rfl
  | succ k ih =>
   exact congrArg (fun l => (l.map fun u => [u ++ [false], u ++ [true]]).flatten) ih
private lemma boPPB (u : List Bool) :
 boolPrefix (paBL u) u.length = u := by
 refine List.ext_getElem? fun i => ?_
 by_cases hi : i < u.length
 · rw [boPGE? _ hi]
   rcases List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩ with h
   simp [paBL, h]
 · rw [List.getElem?_eq_none (by rw [boPL]; omega), List.getElem?_eq_none (by omega)]
private lemma paBLD {f g : (ℕ → Bool) → (ℕ → Bool)} (hf : Continuous f) (hg : Continuous g)
 (heq : ∀ u : List Bool, f (paBL u) = g (paBL u)) : f = g := by
 funext x n
 have h1 : ∃ K₁, ∀ y, (∀ i < K₁, y i = x i) → f y n = f x n := by
  have hmem : {y : ℕ → Bool | f y n = f x n} ∈ nhds x := by
   have hc := ((continuous_apply n).comp hf).continuousAt (x := x)
   rwa [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure] at hc
  rw [nhds_pi, Filter.mem_pi'] at hmem
  rcases hmem with ⟨I, t, ht, hsub⟩
  refine ⟨I.sup (· + 1), fun y hy => hsub fun i hi => ?_⟩
  have hlt : i < I.sup (· + 1) :=
   Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
  rw [hy i hlt]; exact mem_of_mem_nhds (ht i)
 have h2 : ∃ K₂, ∀ y, (∀ i < K₂, y i = x i) → g y n = g x n := by
  have hmem : {y : ℕ → Bool | g y n = g x n} ∈ nhds x := by
   have hc := ((continuous_apply n).comp hg).continuousAt (x := x)
   rwa [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure] at hc
  rw [nhds_pi, Filter.mem_pi'] at hmem
  rcases hmem with ⟨I, t, ht, hsub⟩
  refine ⟨I.sup (· + 1), fun y hy => hsub fun i hi => ?_⟩
  have hlt : i < I.sup (· + 1) :=
   Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
  rw [hy i hlt]; exact mem_of_mem_nhds (ht i)
 rcases h1 with ⟨K₁, hK₁⟩
 rcases h2 with ⟨K₂, hK₂⟩
 let K := max K₁ K₂
 have hag : ∀ i < K, paBL (boolPrefix x K) i = x i := fun i hi => by simp [paBL, boPGE? x hi]
 rw [← hK₁ _ (fun i hi => hag i (lt_of_lt_of_le hi (le_max_left _ _))),
  ← hK₂ _ (fun i hi => hag i (lt_of_lt_of_le hi (le_max_right _ _))),
  congrFun (heq (boolPrefix x K)) n]
private lemma caCU {Q : List Bool → Prop} (hmono : ∀ {u v : List Bool}, u <+: v → Q u → Q v)
 (hall : ∀ x : ℕ → Bool, ∃ k : ℕ, Q (boolPrefix x k)) :
 ∃ K : ℕ, ∀ u ∈ alBL K, Q u := by
 choose k hk using hall
 have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ x : ℕ → Bool, {y : ℕ → Bool | ∀ i < k x, y i = x i} :=
  fun x _ => Set.mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
 rcases isCompact_univ.elim_finite_subcover (fun x => {y : ℕ → Bool | ∀ i < k x,
   y i = x i}) (fun x => isOC x (k x)) hcov with
  ⟨s, hs⟩
 refine ⟨s.sup k, fun u hu => ?_⟩
 have hlen : u.length = s.sup k := meABL.mp hu
 have hmem := hs (Set.mem_univ (paBL u))
 simp only [Set.mem_iUnion] at hmem
 rcases hmem with ⟨x, hxs, hag⟩
 have hkx : k x ≤ u.length := hlen ▸ Finset.le_sup hxs
 have hpref : boolPrefix x (k x) <+: u := by
  rw [← boPEO hag]
  have hbp := boPP (paBL u) hkx
  rwa [boPPB u] at hbp
 exact hmono hpref (hk x)
private def isEV (v : Option ℕ) : Bool :=
 match v with
 | some 1 => true
 | some 2 => true
 | _ => false
private def isAV (v : Option ℕ) : Bool :=
 match v with
 | some w => Nat.blt w 3
 | none => false
private def emNAB (K : ℕ) (u : List Bool) (e n t : ℕ) : Option Bool :=
 if ((List.range (t + 1)).all fun s => isAV (evalOracleN K u (decodeOracle e) s)) &&
  Nat.beq (((List.range t).filter fun s =>
   isEV (evalOracleN K u (decodeOracle e) s)).length) n then
  match evalOracleN K u (decodeOracle e) t with
  | some 1 => some false
  | some 2 => some true
  | _ => none
 else none
private def emNB (K : ℕ) (u : List Bool) (e n : ℕ) : Option Bool :=
  (List.range K).foldl (fun acc t => acc.or (emNAB K u e n t)) none
private def emPB (K : ℕ) (u : List Bool) (e M : ℕ) : Option (List Bool) := (List.range M).foldl
  (fun acc n => acc.bind fun l => (emNB K u e n).map fun b => l ++ [b])
  (some [])
private lemma prIAV : Primrec isAV := (Primrec.option_casesOn Primrec.id (Primrec.const false)
  (prNB1.comp Primrec.snd (Primrec.const 3)).to₂).of_eq fun o => by cases o <;> rfl
private lemma prIEV : Primrec isEV := (Primrec.option_casesOn Primrec.id (Primrec.const false)
  (Primrec.or.comp (prNB.comp Primrec.snd (Primrec.const 1))
   (prNB.comp Primrec.snd (Primrec.const 2))).to₂).of_eq fun o => by
  cases o with
  | none => rfl
  | some w => match w with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
private def deEO : Option ℕ → Option Bool
 | some 1 => some false
 | some 2 => some true
 | _ => none
private lemma prDEO : Primrec deEO := (Primrec.option_casesOn Primrec.id (Primrec.const none)
  (Primrec.cond (prNB.comp Primrec.snd (Primrec.const 1)) (Primrec.const (some false))
   (Primrec.cond (prNB.comp Primrec.snd (Primrec.const 2))
    (Primrec.const (some true)) (Primrec.const none))).to₂).of_eq fun o => by
  cases o with
  | none => rfl
  | some w => match w with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
private lemma prEON :
 Primrec (fun p : (((ℕ × List Bool) × ℕ) × (ℕ × ℕ)) × ℕ =>
  evalOracleN p.1.1.1.1 p.1.1.1.2 (decodeOracle p.1.1.2) p.2) :=
 primrec_evalOracleN.comp (Primrec.pair ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)
  (Primrec.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) Primrec.snd))
private lemma prENA :
 Primrec (fun q : ((ℕ × List Bool) × ℕ) × (ℕ × ℕ) =>
  emNAB q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
 have ht : Primrec (fun q : ((ℕ × List Bool) × ℕ) × (ℕ × ℕ) => q.2.2) :=
  Primrec.snd.comp Primrec.snd
 have hc1 := prLA (Primrec.list_range.comp (Primrec.succ.comp ht)) (prIAV.comp prEON).to₂
 have hfilt : Primrec (fun q : ((ℕ × List Bool) × ℕ) × (ℕ × ℕ) =>
  (List.range q.2.2).filter fun s =>
   isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)) :=
  (Primrec.list_foldl (Primrec.list_range.comp ht) (Primrec.const ([] : List ℕ))
   (Primrec.cond ((prIEV.comp prEON).comp
    (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
     (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
    (Primrec.fst.comp Primrec.snd)).to₂).of_eq fun q => by
   dsimp only
   suffices hf : ∀ (l acc : List ℕ), l.foldl (fun a s =>
    cond (isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)) (a ++ [s]) a) acc =
    acc ++ l.filter (fun s =>
     isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)) from hf _ []
   intro l; induction l with
   | nil => intro acc; simp
   | cons s ls ih =>
    intro acc; rw [List.foldl_cons, List.filter_cons]
    cases isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)
    exacts [ih acc, (ih (acc ++ [s])).trans (by simp [List.append_assoc])]
 have hc2 := prNB.comp (Primrec.list_length.comp hfilt) (Primrec.fst.comp Primrec.snd)
 have hbr := prDEO.comp (prEON.comp (Primrec.pair Primrec.id ht))
 exact (Primrec.cond (Primrec.and.comp hc1 hc2) hbr (Primrec.const none)).of_eq fun q => by
  change cond (((List.range (q.2.2 + 1)).all fun s =>
   isAV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)) &&
   Nat.beq ((List.range q.2.2).filter fun s =>
    isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)).length q.2.1)
   (deEO (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) q.2.2)) none =
   emNAB q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2
  unfold emNAB deEO
  cases hc : (((List.range (q.2.2 + 1)).all fun s =>
   isAV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)) &&
   Nat.beq ((List.range q.2.2).filter fun s =>
    isEV (evalOracleN q.1.1.1 q.1.1.2 (decodeOracle q.1.2) s)).length q.2.1) <;>
   simp
private lemma prENB :
 Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) =>
  emNB q.1.1 q.1.2 q.2.1 q.2.2) := by
 have hstep : Primrec₂ (fun (q : (ℕ × List Bool) × (ℕ × ℕ)) (st : Option Bool × ℕ) =>
  st.1.or (emNAB q.1.1 q.1.2 q.2.1 q.2.2 st.2)) := by
  have hprev : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option Bool × ℕ) => p.2.1) :=
   Primrec.fst.comp Primrec.snd
  have hnew : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option Bool × ℕ) =>
   emNAB p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2) :=
   prENA.comp (Primrec.pair (Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
       (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
     (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)))
  have h1 : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option Bool × ℕ) =>
   p.2.1.or (emNAB p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2)) :=
   (Primrec.option_casesOn hprev hnew
    (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun ⟨_, o, _⟩ => by cases o <;> rfl
  exact h1.to₂
 exact (Primrec.list_foldl
  (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst (α := ℕ × List Bool) (β := ℕ × ℕ))))
  (Primrec.const (none : Option Bool)) hstep).of_eq fun _ => rfl
private lemma prEPB :
 Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) =>
  emPB q.1.1 q.1.2 q.2.1 q.2.2) := by
 have hstep : Primrec₂ (fun (q : (ℕ × List Bool) × (ℕ × ℕ)) (st : Option (List Bool) × ℕ) =>
  st.1.bind fun acc => (emNB q.1.1 q.1.2 q.2.1 st.2).map fun b => acc ++ [b]) := by
  have hacc : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option (List Bool) × ℕ) => p.2.1) :=
   Primrec.fst.comp Primrec.snd
  have hbit : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option (List Bool) × ℕ) =>
   emNB p.1.1.1 p.1.1.2 p.1.2.1 p.2.2) :=
   prENB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
     (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)))
  have h1 : Primrec (fun p : ((ℕ × List Bool) × (ℕ × ℕ)) × (Option (List Bool) × ℕ) =>
   p.2.1.bind fun acc => (emNB p.1.1.1 p.1.1.2 p.1.2.1 p.2.2).map fun b => acc ++ [b]) :=
   (Primrec.option_bind hacc (Primrec.option_map (hbit.comp Primrec.fst)
     (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂).to₂).of_eq
    fun ⟨_, o, _⟩ => by cases o <;> rfl
  exact h1.to₂
 exact (Primrec.list_foldl
  (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd (α := ℕ × List Bool) (β := ℕ × ℕ))))
  (Primrec.const (some ([] : List Bool))) hstep).of_eq fun _ => rfl
private lemma emNAB1 {K : ℕ} {x : ℕ → Bool} {e n t : ℕ} {b : Bool}
 (h : emNAB K (boolPrefix x K) e n t = some b) :
 IsNthEmission (decodeOracle e) x n t ∧ OracleEmitsAt (decodeOracle e) x t b := by
 unfold emNAB at h
 split_ifs at h with hcond
 · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hcond
   rcases hcond with ⟨hal, hcnt⟩
   have hvals : ∀ s ≤ t, ∃ v < 3,
    evalOracleN K (boolPrefix x K) (decodeOracle e) s = some v := by
    intro s hs
    have := hal s (Nat.lt_succ_of_le hs)
    cases ho : evalOracleN K (boolPrefix x K) (decodeOracle e) s with
    | none => simp [isAV, ho] at this
    | some v =>
     simp only [isAV, ho, naBET1] at this; exact ⟨v, this, rfl⟩
   have halive : ∀ r ≤ t + 1, OracleStepAlive (decodeOracle e) x r := fun r hr s hs => by
    rcases hvals s (by omega) with ⟨v, hlt, hv⟩
    exact ⟨v, evONS hv, hlt⟩
   have hemit_iff : ∀ s ≤ t, (∃ b', OracleEmitsAt (decodeOracle e) x s b') ↔
    isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s) = true := by
    intro s hs
    rcases hvals s hs with ⟨v, hlt, hv⟩
    have hvs : v ∈ evalOracle x (decodeOracle e) s := evONS hv
    rw [hv]
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [isEV, Bool.false_eq_true, iff_false]
      rintro ⟨b', _, hb'⟩; have := Part.mem_unique hvs hb'; cases b' <;> simp at this
    · simp only [isEV, iff_true]; exact ⟨false, halive s (by omega), hvs⟩
    · simp only [isEV, iff_true]; exact ⟨true, halive s (by omega), hvs⟩
   have hemt : OracleEmitsAt (decodeOracle e) x t b := by
    refine ⟨halive t (Nat.le_succ t), ?_⟩
    rcases hvals t le_rfl with ⟨v, hlt, hv⟩
    rw [hv] at h
    have hvs : v ∈ evalOracle x (decodeOracle e) t := evONS hv
    match v with
    | 0 => simp at h
    | 1 => simp only [Option.some.injEq] at h; subst h; exact hvs
    | 2 => simp only [Option.some.injEq] at h; subst h; exact hvs
    | _ + 3 => omega
   refine ⟨?_, hemt⟩
   suffices hrec : ∀ m r, r ≤ t → (∃ b', OracleEmitsAt (decodeOracle e) x r b') →
    ((List.range r).filter fun s =>
     isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s)).length = m →
    IsNthEmission (decodeOracle e) x m r from hrec n t le_rfl ⟨b, hemt⟩ hcnt
   intro m
   induction m with
   | zero =>
    intro r hr her h0; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    refine ⟨her, fun s hs hem => ?_⟩
    have := (hemit_iff s (by omega)).mp hem
    exact absurd this (h0 s (List.mem_range.mpr hs))
   | succ m ihm =>
    intro r hr her hlen
    have hex : ∃ u < r, isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) u) = true ∧
     ∀ s, u < s → s < r →
      isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s) = false := by
     clear her
     induction r with
     | zero => simp at hlen
     | succ q ihq =>
      rw [List.range_succ, List.filter_append, List.length_append] at hlen
      cases hq : isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) q)
      · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
         List.length_nil, add_zero] at hlen
        rcases ihq (by omega) hlen with ⟨u, huq, hut, hgap⟩
        refine ⟨u, Nat.lt_succ_of_lt huq, hut, fun s hus hsq => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hsq with hlt | rfl
        · exact hgap s hus hlt
        · exact hq
      · exact ⟨q, Nat.lt_succ_self q, hq, fun s h1 h2 => by omega⟩
    rcases hex with ⟨u, hur, hut, hgap⟩
    have hsplit : List.range r =
     List.range u ++ (u :: (List.range (r - u - 1)).map (· + (u + 1))) := by
     refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
     simp only [List.getElem_range]
     by_cases hiu : i < u
     · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
     · rw [List.getElem_append_right (by simp; omega)]
       by_cases heq : i = u
       · subst heq; simp
       · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - u ≠ 0 by omega)
         simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
         omega
    have htail : List.filter (fun s => isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s))
     (List.map (· + (u + 1)) (List.range (r - u - 1))) = [] := by
     rw [List.filter_eq_nil_iff]; intro s hs; simp only [List.mem_map, List.mem_range] at hs
     rcases hs with ⟨j, hj, rfl⟩
     simp [hgap (j + (u + 1)) (by omega) (by omega)]
    simp only [hsplit, List.filter_append, List.filter_cons, hut, ↓reduceIte, htail,
     List.length_append, List.length_cons, List.length_nil] at hlen
    refine ⟨her, u, hur, ihm u (by omega) ((hemit_iff u (by omega)).mpr hut) (by omega),
     fun s h1 h2 hem => ?_⟩
    have := (hemit_iff s (by omega)).mp hem
    rw [hgap s h1 h2] at this; cases this
private lemma emNAB2 {x : ℕ → Bool} {e n t : ℕ} {b : Bool}
 (hnt : IsNthEmission (decodeOracle e) x n t) (hemt : OracleEmitsAt (decodeOracle e) x t b) :
 ∃ K₀ : ℕ, t < K₀ ∧ ∀ K ≥ K₀,
  emNAB K (boolPrefix x K) e n t = some b := by
 rcases exFOA (t + 1) (isNEA hnt) with ⟨K₁, hK₁⟩
 refine ⟨max K₁ (t + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _),
  fun K hK => ?_⟩
 have hK₁' : K₁ ≤ K := le_trans (le_max_left _ _) hK
 have hvals : ∀ s ≤ t, ∃ v < 3,
  evalOracleN K (boolPrefix x K) (decodeOracle e) s = some v := fun s hs => by
  rcases hK₁ s (Nat.lt_succ_of_le hs) with ⟨v, hlt, hv⟩
  exact ⟨v, hlt, evONL x hK₁' hv⟩
 have hal : ((List.range (t + 1)).all fun s =>
  isAV (evalOracleN K (boolPrefix x K) (decodeOracle e) s)) = true :=
  List.all_eq_true.mpr fun s hs => by
   rcases hvals s (Nat.le_of_lt_succ (List.mem_range.mp hs)) with ⟨v, hlt, hv⟩
   simp [isAV, hv, (naBET1 v 3).mpr hlt]
 have hemit_iff : ∀ s ≤ t, isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s) = true ↔
  ∃ b', OracleEmitsAt (decodeOracle e) x s b' := by
  intro s hs
  rcases hvals s hs with ⟨v, hlt, hv⟩
  have hvs : v ∈ evalOracle x (decodeOracle e) s := evONS hv
  rw [hv]
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simp only [isEV, Bool.false_eq_true, false_iff]
    rintro ⟨b', _, hb'⟩; have := Part.mem_unique hvs hb'; cases b' <;> simp at this
  · simp only [isEV, true_iff]
    exact ⟨false, fun r hr => isNEA hnt r (by omega), hvs⟩
  · simp only [isEV, true_iff]
    exact ⟨true, fun r hr => isNEA hnt r (by omega), hvs⟩
 have hcnt : ((List.range t).filter fun s =>
  isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s)).length = n := by
  suffices hrec : ∀ m r, r ≤ t → IsNthEmission (decodeOracle e) x m r →
   ((List.range r).filter fun s =>
    isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s)).length = m from
   hrec n t le_rfl hnt
  intro m
  induction m with
  | zero =>
   intro r hr h0; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro s hs
   have hsr := List.mem_range.mp hs
   rw [hemit_iff s (by omega)]
   exact h0.2 s hsr
  | succ m ihm =>
   intro r hr ⟨_, u, hur, hnu, hgap⟩
   have hsplit : List.range r =
    List.range u ++ (u :: (List.range (r - u - 1)).map (· + (u + 1))) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_range]
    by_cases hiu : i < u
    · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases heq : i = u
      · subst heq; simp
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - u ≠ 0 by omega)
        simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
         List.getElem_range]
        omega
   have hut : isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) u) = true := by
    rw [hemit_iff u (by omega)]; cases m <;> exact hnu.1
   have htail : List.filter (fun s => isEV (evalOracleN K (boolPrefix x K) (decodeOracle e) s))
    (List.map (· + (u + 1)) (List.range (r - u - 1))) = [] := by
    rw [List.filter_eq_nil_iff]; intro s hs; simp only [List.mem_map, List.mem_range] at hs
    rcases hs with ⟨j, hj, rfl⟩
    rw [hemit_iff _ (by omega)]; exact hgap _ (by omega) (by omega)
   simp only [hsplit, List.filter_append, List.filter_cons, hut, ↓reduceIte, htail,
    List.length_append, ihm u (by omega) hnu]; simp
 rcases hvals t le_rfl with ⟨vt, _, hvt⟩
 have hvt_eq : vt = cond b 2 1 := Part.mem_unique (evONS hvt) hemt.2
 unfold emNAB; simp only [hal, hcnt, Nat.beq_refl, Bool.and_self, ↓reduceIte, hvt, hvt_eq]
 cases b <;> rfl
private lemma foFSE {α : Type} {l : List ℕ} {f : ℕ → Option α} {v : α} :
 l.foldl (fun acc t => acc.or (f t))
  none = some v → ∃ t ∈ l, f t = some v := by
 suffices h : ∀ init : Option α, l.foldl (fun acc t => acc.or (f t))
   init = some v → init = some v ∨ ∃ t ∈ l, f t = some v by
  intro h0; exact (h none h0).resolve_left fun hc => by cases hc
 induction l with
 | nil => intro init h; exact Or.inl h
 | cons a as ih =>
  intro init h
  cases init with
  | some w =>
   have hconst : ∀ xs : List ℕ, xs.foldl (fun acc t => acc.or (f t))
    (some w) = some w := by
    intro xs; induction xs <;> simp [*]
   rw [List.foldl_cons, Option.some_or, hconst] at h; exact Or.inl h
  | none =>
   rw [List.foldl_cons] at h
   rcases ih (f a) h with hfa | ⟨t, ht, hft⟩
   · exact Or.inr ⟨a, List.Mem.head _, hfa⟩
   · exact Or.inr ⟨t, List.Mem.tail _ ht, hft⟩
private lemma foFSO {α : Type} {l : List ℕ} {f : ℕ → Option α} {t₀ : ℕ}
 {v : α} (ht : t₀ ∈ l) (hv : f t₀ = some v) :
 ∃ w : α, l.foldl (fun acc t => acc.or (f t))
  none = some w := by
 have hconst : ∀ (w : α) (xs : List ℕ), xs.foldl (fun acc t => acc.or (f t))
  (some w) = some w := fun w xs => by induction xs <;> simp [*]
 induction l with
 | nil => cases ht
 | cons a as ih =>
  rw [List.foldl_cons]
  cases hfa : f a with
  | some w => exact ⟨w, hconst w as⟩
  | none =>
   rcases List.mem_cons.mp ht with rfl | hmem
   · rw [hv] at hfa; cases hfa
   · exact ih hmem
private lemma emNBS {K : ℕ} {x : ℕ → Bool} {e n : ℕ} {b : Bool}
 (h : emNB K (boolPrefix x K) e n = some b) :
 ∃ t < K, IsNthEmission (decodeOracle e) x n t ∧ OracleEmitsAt (decodeOracle e) x t b := by
 unfold emNB at h
 rcases foFSE h with ⟨t, ht, hft⟩
 exact ⟨t, List.mem_range.mp ht, emNAB1 hft⟩
private lemma emNBC {x : ℕ → Bool} {e n : ℕ} {f : (ℕ → Bool) → (ℕ → Bool)}
 (hf : DefinesCantorMap (decodeOracle e) f) :
 ∃ K₀ : ℕ, ∀ K ≥ K₀, emNB K (boolPrefix x K) e n = some (f x n) := by
 rcases hf x n with ⟨t, hnt, hemt⟩
 rcases emNAB2 hnt hemt with ⟨K₀, htK, hK₀⟩
 refine ⟨K₀, fun K hK => ?_⟩
 rcases foFSO (l := List.range K) (t₀ := t)
  (List.mem_range.mpr (lt_of_lt_of_le htK hK)) (hK₀ K hK) with ⟨b, hb⟩
 have hb0 : emNB K (boolPrefix x K) e n = some b := hb
 clear hb; rename' hb0 => hb
 rcases emNBS hb with ⟨t', _, hnt', hemt'⟩
 have htt : t' = t := isNEU hnt' hnt
 subst htt; rw [orEAU hemt' hemt] at hb; exact hb
private lemma emNBM {K₁ K₂ : ℕ} {u v : List Bool} {e n : ℕ} {b : Bool}
 (hK : K₁ ≤ K₂) (huv : u <+: v) (hu : u.length = K₁) (hv : v.length = K₂)
 (h : emNB K₁ u e n = some b) :
 emNB K₂ v e n = some b := by
 let x := paBL v
 have hbv : boolPrefix x K₂ = v := hv ▸ boPPB v
 have hbu : boolPrefix x K₁ = u := by
  rcases huv with ⟨w, rfl⟩
  have ht : (u ++ w).take u.length = u := List.take_left
  have hpx : boolPrefix x K₁ = (boolPrefix x K₂).take K₁ := by
   refine List.ext_getElem? fun i => ?_
   rw [List.getElem?_take]
   by_cases hi : i < K₁
   · simp [hi, boPGE? x hi, boPGE? x (lt_of_lt_of_le hi hK)]
   · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
  rw [hpx, hbv, ← hu, ht]
 rw [← hbu] at h
 rcases emNBS h with ⟨t, htK, hnt, hemt⟩
 have hft : emNAB K₂ (boolPrefix x K₂) e n t = some b := by
  have h' := h; unfold emNB at h'
  rcases foFSE h' with ⟨t₁, _, hft₁⟩
  have htt : t₁ = t := isNEU (emNAB1 hft₁).1 hnt
  rw [htt] at hft₁; unfold emNAB at hft₁ ⊢
  split_ifs at hft₁ with hcond
  · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at hcond
    have hsame : ∀ s ≤ t, evalOracleN K₂ (boolPrefix x K₂) (decodeOracle e) s =
     evalOracleN K₁ (boolPrefix x K₁) (decodeOracle e) s := fun s hs => by
     have ha := hcond.1 s (Nat.lt_succ_of_le hs)
     cases ho : evalOracleN K₁ (boolPrefix x K₁) (decodeOracle e) s with
     | none => simp [isAV, ho] at ha
     | some w => exact evONL x hK ho
    have hal2 : ((List.range (t + 1)).all fun s =>
     isAV (evalOracleN K₂ (boolPrefix x K₂) (decodeOracle e) s)) = true :=
     List.all_eq_true.mpr fun s hs => by
      have hs' := List.mem_range.mp hs
      rw [hsame s (Nat.le_of_lt_succ hs')]; exact hcond.1 s hs'
    have hfilt2 : ((List.range t).filter fun s =>
     isEV (evalOracleN K₂ (boolPrefix x K₂) (decodeOracle e) s)) =
     ((List.range t).filter fun s =>
     isEV (evalOracleN K₁ (boolPrefix x K₁) (decodeOracle e) s)) :=
     List.filter_congr fun s hs =>
      congrArg isEV (hsame s (Nat.le_of_lt (List.mem_range.mp hs)))
    have hc2 : (((List.range (t + 1)).all fun s =>
     isAV (evalOracleN K₂ (boolPrefix x K₂) (decodeOracle e) s)) &&
     Nat.beq ((List.range t).filter fun s =>
      isEV (evalOracleN K₂ (boolPrefix x K₂) (decodeOracle e) s)).length n) = true := by
     rw [hal2, hfilt2, hcond.2]; simp
    rw [if_pos hc2, hsame t le_rfl]; exact hft₁
 rw [← hbv]
 rcases foFSO (l := List.range K₂) (t₀ := t)
  (List.mem_range.mpr (lt_of_lt_of_le htK hK)) hft with ⟨b', hb'⟩
 have hb0 : emNB K₂ (boolPrefix x K₂) e n = some b' := hb'
 clear hb'; rename' hb0 => hb'
 rcases emNBS hb' with ⟨t', _, hnt', hemt'⟩
 have htt : t' = t := isNEU hnt' hnt
 subst htt; rwa [orEAU hemt' hemt] at hb'
private lemma emPBS {K : ℕ} {x : ℕ → Bool} {e M : ℕ} {w : List Bool}
 {f : (ℕ → Bool) → (ℕ → Bool)} (hf : DefinesCantorMap (decodeOracle e) f)
 (h : emPB K (boolPrefix x K) e M = some w) :
 w = boolPrefix (f x) M := by
 induction M generalizing w with
 | zero =>
  simp only [emPB, List.range_zero, List.foldl_nil, Option.some.injEq] at h; exact h.symm
 | succ M ih =>
  simp only [emPB, List.range_succ, List.foldl_append, List.foldl_cons,
   List.foldl_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨l, hl, b, hb, rfl⟩
  rw [ih hl, boolPrefix]
  rcases emNBS hb with ⟨t, _, hnt, hemt⟩
  rcases hf x M with ⟨t', hnt', hemt'⟩
  have htt : t = t' := isNEU hnt hnt'
  subst htt; rw [orEAU hemt hemt']
private lemma emPBC {x : ℕ → Bool} {e : ℕ} {f : (ℕ → Bool) → (ℕ → Bool)}
 (hf : DefinesCantorMap (decodeOracle e) f) (M : ℕ) :
 ∃ K₀ : ℕ, ∀ K ≥ K₀, emPB K (boolPrefix x K) e M =
  some (boolPrefix (f x) M) := by
 induction M with
 | zero => exact ⟨0, fun _ _ => rfl⟩
 | succ M ih =>
  rcases ih with ⟨K₁, hK₁⟩
  rcases emNBC (n := M) hf (x := x) with ⟨K₂, hK₂⟩
  refine ⟨max K₁ K₂, fun K hK => ?_⟩
  simp only [emPB, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (emPB K (boolPrefix x K) e M).bind _ = _
  rw [hK₁ K (le_trans (le_max_left _ _) hK), Option.bind_some,
   hK₂ K (le_trans (le_max_right _ _) hK), Option.map_some, boolPrefix]
private lemma prBLB : Primrec₂ (fun a b : List Bool => a == b) := (Primrec.and.comp
  (prNB.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  (prLA (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) (Primrec.beq.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
  fun ⟨a, b⟩ => by
   cases hc : (a == b)
   · have hne : a ≠ b := fun h => by simp [h] at hc
     dsimp only; rw [hc, Bool.and_eq_false_iff]
     by_cases hlen : a.length = b.length
     · right
       refine List.all_eq_false.mpr ?_
       by_contra hnot; push Not at hnot
       refine hne (List.ext_getElem hlen fun i h1 h2 => ?_)
       have hi := hnot i (List.mem_range.mpr h1)
       simp only [beq_iff_eq, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.some.injEq] at hi
       exact hi
     · left
       cases hb0 : Nat.beq a.length b.length; · rfl
       exact absurd ((naBET _ _).mp hb0) hlen
   · rw [beq_iff_eq.mp hc]; simp [Nat.beq_refl]
private lemma prBOL : Primrec₂ (fun a b : Option (List Bool) => a == b) :=
 (Primrec.option_casesOn Primrec.fst (Primrec.not.comp (Primrec.option_isSome.comp Primrec.snd))
  (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
   (prBLB.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).of_eq
  fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
private lemma isP0E : IsPi02 EffectiveCantorTotal := by
 let chk : ℕ × (ℕ × ℕ) → Bool := fun q =>
  (alBL q.2.2).all fun u => (emNB q.2.2 u q.1 q.2.1).isSome
 have hchk : Primrec chk := prLA (prABL.comp (Primrec.snd.comp Primrec.snd))
   (Primrec.option_isSome.comp (prENB.comp (Primrec.pair
     (Primrec.pair ((Primrec.snd.comp Primrec.snd).comp Primrec.fst) Primrec.snd)
     (Primrec.pair (Primrec.fst.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).comp Primrec.fst))))).to₂
 refine ⟨fun q => chk q = true, coPIB.mpr ⟨chk, hchk.to_comp, fun _ => Iff.rfl⟩, fun e => ?_⟩
 constructor
 · rintro ⟨f, hf⟩ n
   have hall : ∀ x : ℕ → Bool, ∃ k, (emNB k (boolPrefix x k) e n).isSome = true :=
    fun x => by
     rcases emNBC (n := n) hf (x := x) with ⟨K₀, hK₀⟩
     exact ⟨K₀, by rw [hK₀ K₀ le_rfl]; rfl⟩
   rcases caCU (Q := fun u => (emNB u.length u e n).isSome = true)
    (fun {u v} huv hu => by
     rcases Option.isSome_iff_exists.mp hu with ⟨b, hb⟩
     rw [emNBM huv.length_le huv rfl rfl hb]; rfl)
    (fun x => by rcases hall x with ⟨k, hk⟩; exact ⟨k, by rwa [boPL]⟩) with
    ⟨K, hK⟩
   refine ⟨K, List.all_eq_true.mpr fun u hu => ?_⟩
   have hlen := meABL.mp hu
   simpa [hlen] using hK u hu
 · intro hall
   have hex : ∀ (x : ℕ → Bool) (n : ℕ), ∃ b : Bool, ∃ t : ℕ,
    IsNthEmission (decodeOracle e) x n t ∧ OracleEmitsAt (decodeOracle e) x t b := by
    intro x n
    rcases hall n with ⟨K, hK⟩
    have hu := List.all_eq_true.mp hK (boolPrefix x K) (meABL.mpr (boPL x K))
    rcases Option.isSome_iff_exists.mp hu with ⟨b, hb⟩
    rcases emNBS hb with ⟨t, _, hnt, hemt⟩
    exact ⟨b, t, hnt, hemt⟩
   choose f hf using fun x n => hex x n
   exact ⟨f, hf⟩
private lemma isP0E1 : IsPi02 EffectiveCantorInjective := by
 let sep : ℕ → ℕ → ℕ → Bool := fun e m K =>
  !Nat.blt K m &&
   (alBL K).all fun u =>
    (alBL K).all fun v =>
     (u.take m == v.take m) ||
      (List.range K).any fun n =>
       match emNB K u e n, emNB K v e n with
       | some b₁, some b₂ => !(b₁ == b₂)
       | _, _ => false
 have hsep : Primrec (fun q : ℕ × (ℕ × ℕ) => sep q.1 q.2.1 q.2.2) := by
  have he := Primrec.fst (α := ℕ) (β := ℕ × ℕ)
  have hm := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have hK := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))
  have hneqOpt : Primrec₂ (fun o₁ o₂ : Option Bool =>
   match o₁, o₂ with
   | some b₁, some b₂ => !(b₁ == b₂)
   | _, _ => false) :=
   (Primrec.option_casesOn (Primrec.fst (α := Option Bool) (β := Option Bool)) (Primrec.const false)
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
     (Primrec.not.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.fst)
      Primrec.snd)).to₂).to₂).of_eq fun p => by
    rcases p with ⟨o₁, o₂⟩; cases o₁ <;> cases o₂ <;> rfl
  have hpairNeq : Primrec (fun t : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
   match emNB t.1.1.1.2.2 t.1.1.2 t.1.1.1.1 t.2,
    emNB t.1.1.1.2.2 t.1.2 t.1.1.1.1 t.2 with
   | some b₁, some b₂ => !(b₁ == b₂)
   | _, _ => false) := by
   have hK0 : Primrec (fun t : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ => t.1.1.1.2.2) :=
    (hK.comp Primrec.fst).comp (Primrec.fst.comp Primrec.fst)
   have he0 : Primrec (fun t : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ => t.1.1.1.1) :=
    (he.comp Primrec.fst).comp (Primrec.fst.comp Primrec.fst)
   have hu0 : Primrec (fun t : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ => t.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
   have hv0 : Primrec (fun t : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ => t.1.2) :=
    Primrec.snd.comp Primrec.fst
   exact (hneqOpt.comp
    (prENB.comp (Primrec.pair (Primrec.pair hK0 hu0) (Primrec.pair he0 Primrec.snd)))
    (prENB.comp (Primrec.pair (Primrec.pair hK0 hv0) (Primrec.pair he0 Primrec.snd)))).of_eq fun _
      => rfl
  have hany : Primrec (fun s : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool =>
   (List.range s.1.1.2.2).any fun n =>
    match emNB s.1.1.2.2 s.1.2 s.1.1.1 n,
     emNB s.1.1.2.2 s.2 s.1.1.1 n with
    | some b₁, some b₂ => !(b₁ == b₂)
    | _, _ => false) :=
   prLA1 (Primrec.list_range.comp ((hK.comp Primrec.fst).comp Primrec.fst)) hpairNeq.to₂
  have heqTake : Primrec (fun s : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool =>
   s.1.2.take s.1.1.2.1 == s.2.take s.1.1.2.1) :=
   prBLB.comp (Primrec.list_take.comp ((hm.comp Primrec.fst).comp Primrec.fst)
     (Primrec.snd.comp Primrec.fst))
    (Primrec.list_take.comp ((hm.comp Primrec.fst).comp Primrec.fst) Primrec.snd)
  have hinner := prLA (prABL.comp (hK.comp Primrec.fst)) (Primrec.or.comp heqTake hany).to₂
  have houter := prLA (prABL.comp hK) hinner.to₂
  exact Primrec.and.comp (Primrec.not.comp (prNB1.comp hK hm)) houter
 have hpi : IsPi02 (fun e => EffectiveCantorTotal e ∧ ∀ m, ∃ K, sep e m K = true) := isP0A isP0E
   ⟨fun q => sep q.1 q.2.1 q.2.2 = true,
    coPIB.mpr ⟨_, hsep.to_comp, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
 rcases hpi with ⟨R, hR, hiff⟩
 refine ⟨R, hR, fun e => Iff.trans ?_ (hiff e)⟩
 constructor
 · rintro ⟨f, hf, hinj⟩
   refine ⟨⟨f, hf⟩, fun m => ?_⟩
   have hpoint : ∀ p : (ℕ → Bool) × (ℕ → Bool), ∃ k : ℕ, m ≤ k ∧
    (boolPrefix p.1 m = boolPrefix p.2 m ∨ ∃ n < k,
     emNB k (boolPrefix p.1 k) e n = some (f p.1 n) ∧
     emNB k (boolPrefix p.2 k) e n = some (f p.2 n) ∧
     f p.1 n ≠ f p.2 n) := fun p => by
    by_cases heq : boolPrefix p.1 m = boolPrefix p.2 m
    · exact ⟨m, le_rfl, Or.inl heq⟩
    · have hne : p.1 ≠ p.2 := fun h => heq (by rw [h])
      have hfn : ∃ n, f p.1 n ≠ f p.2 n := by
       by_contra hall; exact hne (hinj (funext fun n => not_not.mp (not_exists.mp hall n)))
      rcases hfn with ⟨n, hnf⟩
      rcases emNBC (n := n) hf (x := p.1) with ⟨K₁, hK₁⟩
      rcases emNBC (n := n) hf (x := p.2) with ⟨K₂, hK₂⟩
      let k := max (max m (n + 1)) (max K₁ K₂)
      exact ⟨k, le_trans (le_max_left _ _) (le_max_left _ _),
       Or.inr ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n)
        (le_trans (le_max_right _ _) (le_max_left _ _)),
        hK₁ k (le_trans (le_max_left _ _) (le_max_right _ _)),
        hK₂ k (le_trans (le_max_right _ _) (le_max_right _ _)), hnf⟩⟩
   choose kp hkp using hpoint
   have hopen : ∀ p : (ℕ → Bool) × (ℕ → Bool), IsOpen {q : (ℕ → Bool) × (ℕ → Bool) |
     (∀ i < kp p, q.1 i = p.1 i) ∧ (∀ i < kp p, q.2 i = p.2 i)} :=
    fun p => (isOC p.1 (kp p)).prod (isOC p.2 (kp p))
   rcases isCompact_univ.elim_finite_subcover
    (fun p : (ℕ → Bool) × (ℕ → Bool) =>
     {q : (ℕ → Bool) × (ℕ → Bool) | (∀ i < kp p, q.1 i = p.1 i) ∧ (∀ i < kp p, q.2 i = p.2 i)})
    hopen (fun p _ => Set.mem_iUnion.mpr ⟨p, fun _ _ => rfl, fun _ _ => rfl⟩) with ⟨s, hs⟩
   let K := max m (s.sup kp)
   refine ⟨K, ?_⟩
   have hnlt : Nat.blt K m = false := by
    cases hc : Nat.blt K m; · rfl
    have := (naBET1 K m).mp hc
    have : m ≤ K := le_max_left _ _; omega
   simp only [sep, hnlt, Bool.not_false, Bool.true_and, List.all_eq_true]; intro u hu v hv
   have hlu : u.length = K := meABL.mp hu
   have hlv : v.length = K := meABL.mp hv
   have hmem := hs (Set.mem_univ (paBL u, paBL v))
   simp only [Set.mem_iUnion] at hmem
   rcases hmem with ⟨p, hps, hagu, hagv⟩
   have hle : kp p ≤ K := le_trans (Finset.le_sup hps) (le_max_right _ _)
   rcases hkp p with ⟨hmk, hsame | ⟨n, hnk, he1, he2, hnf⟩⟩
   · have htu : u.take m = boolPrefix p.1 m := by
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_take]
      by_cases hi : i < m
      · have hiK : i < u.length := by omega
        have := hagu i (lt_of_lt_of_le hi hmk)
        simp only [paBL, List.getElem?_eq_getElem hiK, Option.getD_some] at this
        simp [hi, List.getElem?_eq_getElem hiK, this, boPGE? p.1 hi]
      · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
     have htv : v.take m = boolPrefix p.2 m := by
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_take]
      by_cases hi : i < m
      · have hiK : i < v.length := by omega
        have := hagv i (lt_of_lt_of_le hi hmk)
        simp only [paBL, List.getElem?_eq_getElem hiK, Option.getD_some] at this
        simp [hi, List.getElem?_eq_getElem hiK, this, boPGE? p.2 hi]
      · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
     simp [htu, htv, hsame]
   · refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨n,
      List.mem_range.mpr (lt_of_lt_of_le hnk hle), ?_⟩))
     have hpu : boolPrefix p.1 (kp p) <+: u := by
      rw [← boPEO hagu]
      have hbp := boPP (paBL u) hle
      rwa [← hlu, boPPB u] at hbp
     have hpv : boolPrefix p.2 (kp p) <+: v := by
      rw [← boPEO hagv]
      have hbp := boPP (paBL v) hle
      rwa [← hlv, boPPB v] at hbp
     rw [emNBM hle hpu (boPL _ _) hlu he1, emNBM hle hpv (boPL _ _) hlv he2]; simpa using hnf
 · rintro ⟨⟨f, hf⟩, hsepAll⟩
   refine ⟨f, hf, fun x y hxy => funext fun i => ?_⟩
   rcases hsepAll (i + 1) with ⟨K, hK⟩
   simp only [sep, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hK
   have hmK : i + 1 ≤ K := by
    by_contra hnot
    have := (naBET1 K (i + 1)).mpr (by omega)
    rw [this] at hK; cases hK.1
   have hinst := hK.2 (boolPrefix x K) (meABL.mpr (boPL x K))
    (boolPrefix y K) (meABL.mpr (boPL y K))
   rcases Bool.or_eq_true_iff.mp hinst with heq | hdiff
   · have hbeq : (boolPrefix x K).take (i + 1) = (boolPrefix y K).take (i + 1) := eq_of_beq heq
     have hgi := congrArg (fun l => l[i]?) hbeq
     simp only [List.getElem?_take, Nat.lt_succ_self i, ↓reduceIte,
      boPGE? x (lt_of_lt_of_le (Nat.lt_succ_self i) hmK),
      boPGE? y (lt_of_lt_of_le (Nat.lt_succ_self i) hmK),
      Option.some.injEq] at hgi
     exact hgi
   · rcases List.any_eq_true.mp hdiff with ⟨n, _, hn⟩
     cases hx : emNB K (boolPrefix x K) e n with
     | none => simp [hx] at hn
     | some b₁ =>
      cases hy : emNB K (boolPrefix y K) e n with
      | none => simp [hx, hy] at hn
      | some b₂ =>
       simp only [hx, hy] at hn
       rcases emNBS hx with ⟨t₁, _, hnt₁, hemt₁⟩
       rcases emNBS hy with ⟨t₂, _, hnt₂, hemt₂⟩
       rcases hf x n with ⟨tx, hntx, hemtx⟩
       rcases hf y n with ⟨ty, hnty, hemty⟩
       have hb₁ : b₁ = f x n := orEAU (isNEU hnt₁ hntx ▸ hemt₁) hemtx
       have hb₂ : b₂ = f y n := orEAU (isNEU hnt₂ hnty ▸ hemt₂) hemty
       rw [hb₁, hb₂, hxy] at hn; simp at hn
private lemma isP0E2 : IsPi02 EffectiveCantorSurjective := by
 let hit : ℕ × (ℕ × ℕ) → Bool := fun q =>
  let w : List Bool := (Encodable.decode (α := List Bool) q.2.1).getD []
  (alBL q.2.2).any fun u =>
   emPB q.2.2 u q.1 w.length == some w
 have hhit : Primrec hit := by
  have hw : Primrec (fun q : ℕ × (ℕ × ℕ) =>
   (Encodable.decode (α := List Bool) q.2.1).getD []) :=
   Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const [])
  refine prLA1 (prABL.comp (Primrec.snd.comp Primrec.snd)) ?_
  have hep := prEPB.comp (Primrec.pair
    (Primrec.pair ((Primrec.snd.comp Primrec.snd).comp Primrec.fst) Primrec.snd)
    (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp (hw.comp Primrec.fst))))
  exact (prBOL.comp hep (Primrec.option_some.comp (hw.comp Primrec.fst))).to₂
 have hpi : IsPi02 (fun e => EffectiveCantorTotal e ∧ ∀ a, ∃ K, hit (e, (a, K)) = true) :=
  isP0A isP0E ⟨fun q => hit q = true,
    coPIB.mpr ⟨hit, hhit.to_comp, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
 rcases hpi with ⟨R, hR, hiff⟩
 refine ⟨R, hR, fun e => ?_⟩
 rw [← hiff e]; constructor
 · rintro ⟨f, hf, hsurj⟩
   refine ⟨⟨f, hf⟩, fun a => ?_⟩
   let w : List Bool := (Encodable.decode (α := List Bool) a).getD []
   rcases hsurj (paBL w) with ⟨x, hfx⟩
   rcases emPBC hf w.length (x := x) with ⟨K, hK⟩
   refine ⟨K, List.any_eq_true.mpr ⟨boolPrefix x K, meABL.mpr (boPL x K), ?_⟩⟩
   have heq := hK K le_rfl
   rw [hfx, boPPB w] at heq; simp [w, heq]
 · rintro ⟨⟨f, hf⟩, hhitAll⟩
   refine ⟨f, hf, fun y => ?_⟩
   have hclosed : IsClosed (Set.range f) :=
    (isCompact_range (continuous_of_definesCantorMap hf)).isClosed
   suffices hmem : y ∈ closure (Set.range f) by rwa [hclosed.closure_eq] at hmem
   rw [mem_closure_iff]; intro U hU hyU
   have hnhds : U ∈ nhds y := hU.mem_nhds hyU
   rw [nhds_pi, Filter.mem_pi'] at hnhds
   rcases hnhds with ⟨I, t, ht, hsub⟩
   let m := I.sup (· + 1)
   rcases hhitAll (Encodable.encode (boolPrefix y m)) with ⟨K, hK⟩
   simp only [hit, Encodable.encodek, Option.getD_some, List.any_eq_true] at hK
   rcases hK with ⟨u, hu, hep⟩
   have hlu : u.length = K := meABL.mp hu
   have hbp : boolPrefix (paBL u) K = u := hlu ▸ boPPB u
   have hep' : emPB K (boolPrefix (paBL u) K) e m =
    some (boolPrefix y m) := by
    rw [boPL] at hep; rw [hbp]; exact eq_of_beq hep
   have hfx := (emPBS hf hep').symm
   refine ⟨f (paBL u), ?_, Set.mem_range_self _⟩
   refine hsub fun i hi => ?_
   have him : i < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
   have hgi := congrArg (fun l => l[i]?) hfx
   rw [boPGE? _ him, boPGE? _ him, Option.some.injEq] at hgi
   rw [hgi]; exact mem_of_mem_nhds (ht i)
private lemma pi0OO {Q : ℕ → Prop} (hQ : IsPi02 Q) :
 ∃ g : ℕ → ℕ, Primrec g ∧ Function.Injective g ∧
  (∀ m, Q m → DefinesCantorHomeo (decodeOracle (g m)) (Homeomorph.refl (ℕ → Bool))) ∧
  (∀ m, ¬Q m → ¬EffectiveCantorTotal (g m)) := by
 rcases hQ with ⟨R, hR, hRQ⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 have htestC : Computable (fun p : ℕ =>
  cond (b (p.unpair.1.unpair.1, (p.unpair.1.unpair.2, p.unpair.2))) 0 1) :=
  Computable.cond (hb.comp (Computable.pair
    ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair)).to_comp
    (Computable.pair
     ((Primrec.snd.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair)).to_comp
     (Primrec.snd.comp Primrec.unpair).to_comp)))
   (Computable.const 0) (Computable.const 1)
 rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp htestC.partrec) with ⟨cT, hcT⟩
 let mach : ℕ → OracleCode := fun m =>
  let wait : OracleCode := .comp (.rfind' (emPC cT))
    (.pair (.pair (emPC (Nat.Partrec.Code.const m)) orI) .zero)
  .comp .succ (.comp .oracle (.comp .left (.pair orI wait)))
 let g : ℕ → ℕ := fun m => encodeOracle (mach m)
 have hconstE : Primrec (fun m : ℕ =>
  encodeOracle (emPC (Nat.Partrec.Code.const m))) :=
  prEEP.comp Nat.Partrec.Code.primrec_const
 have hg : Primrec g := by
  let pP : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f₁ f₂ m => 4 * Nat.pair (f₁ m) (f₂ m) + 5
  let pC : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun f₁ f₂ m => 4 * Nat.pair (f₁ m) (f₂ m) + 6
  have hpP : ∀ {f₁ f₂}, Primrec f₁ → Primrec f₂ → Primrec (pP f₁ f₂) := fun h₁ h₂ =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp h₁ h₂))
    (Primrec.const 5)
  have hpC : ∀ {f₁ f₂}, Primrec f₁ → Primrec f₂ → Primrec (pC f₁ f₂) := fun h₁ h₂ =>
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp h₁ h₂))
    (Primrec.const 6)
  have hwait := hpC (Primrec.const (encodeOracle (.rfind' (emPC cT))))
   (hpP (hpP hconstE (Primrec.const (encodeOracle orI))) (Primrec.const (encodeOracle .zero)))
  exact (hpC (Primrec.const (encodeOracle .succ)) (hpC (Primrec.const (encodeOracle .oracle))
    (hpC (Primrec.const (encodeOracle .left))
     (hpP (Primrec.const (encodeOracle orI)) hwait)))).of_eq fun m => by
   simp [g, mach, pP, pC, encodeOracle]
 have hginj : Function.Injective g := fun m₁ m₂ h => by
  have hm := enOI h
  simp only [mach, OracleCode.comp.injEq, OracleCode.pair.injEq, true_and, and_true] at hm
  exact Nat.Partrec.Code.const_inj (emPCI hm)
 have heval_mach : ∀ m (x : ℕ → Bool) n v, v ∈ evalOracle x (mach m) n ↔
  (∃ w, b (m, (n, w)) = true) ∧ v = cond (x n) 2 1 := by
  intro m x n v
  have hdom_iff : (evalOracle x (.rfind' (emPC cT))
   (Nat.pair (Nat.pair m n) 0)).Dom ↔ ∃ w, b (m, (n, w)) = true := by
   rw [Part.dom_iff_mem]
   have hstep : ∀ d, evalOracle x (emPC cT)
    (Nat.pair (Nat.pair m n) d) = Part.some (cond (b (m, (n, d))) 0 1) := fun d => by
    rw [evOEP, hcT]
    simp [Nat.unpair_pair]
   have hrf_eq : evalOracle x (.rfind' (emPC cT)) (Nat.pair (Nat.pair m n) 0) =
    Nat.rfind fun d => Part.some (Nat.beq (cond (b (m, (n, d))) 0 1) 0) := by
    ext d; simp [evalOracle, Nat.unpaired, Nat.unpair_pair, hstep, Part.map_eq_map]
   rw [hrf_eq]; constructor
   · rintro ⟨d, hd⟩
     rcases Nat.mem_rfind.mp hd with ⟨h1, _⟩
     rw [Part.mem_some_iff] at h1
     exact ⟨d, by cases hc : b (m, (n, d)) <;> simp [hc, cond] at h1 ⊢⟩
   · rintro ⟨w, hw⟩
     induction w using Nat.strong_induction_on with
     | h w ih =>
      by_cases hprev : ∃ j < w, b (m, (n, j)) = true
      · rcases hprev with ⟨j, hjw, hj⟩; exact ih j hjw hj
      · refine ⟨w, Nat.mem_rfind.mpr ⟨by simp [hw, cond], fun {j} hjw => ?_⟩⟩
        cases hbj : b (m, (n, j))
        · exact Part.mem_some_iff.mpr rfl
        · exact absurd ⟨j, hjw, hbj⟩ hprev
  have heq_part : evalOracle x (mach m) n =
   (evalOracle x (.rfind' (emPC cT)) (Nat.pair (Nat.pair m n) 0)).bind
    fun _ => Part.some (cond (x n) 2 1) := by
   ext u
   have harg : evalOracle x (.comp (.rfind' (emPC cT))
    (.pair (.pair (emPC (Nat.Partrec.Code.const m)) orI) .zero)) n =
    evalOracle x (.rfind' (emPC cT)) (Nat.pair (Nat.pair m n) 0) := by
    simp [evalOracle, evOEP, Nat.Partrec.Code.eval_const, evOI, Seq.seq, Part.map_eq_map, pfPA]
   change u ∈ ((evalOracle x (.pair orI (.comp (.rfind' (emPC cT))
    (.pair (.pair (emPC (Nat.Partrec.Code.const m)) orI) .zero))) n >>=
    evalOracle x .left) >>= evalOracle x .oracle) >>= evalOracle x .succ ↔ _
   simp only [pfMB]
   have hpr : ∀ q, q ∈ evalOracle x (.pair orI (.comp (.rfind' (emPC cT))
    (.pair (.pair (emPC (Nat.Partrec.Code.const m)) orI) .zero))) n ↔
    ∃ t ∈ evalOracle x (.rfind' (emPC cT)) (Nat.pair (Nat.pair m n) 0),
     q = Nat.pair n t := fun q => by
    change q ∈ (Nat.pair <$> evalOracle x orI n) <*> evalOracle x (.comp (.rfind' (emPC cT))
      (.pair (.pair (emPC (Nat.Partrec.Code.const m)) orI) .zero)) n ↔ _
    rw [evOI, harg]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, Part.mem_map_iff]
    exact ⟨fun ⟨t, ht, hq⟩ => ⟨t, ht, hq.symm⟩, fun ⟨t, ht, hq⟩ => ⟨t, ht, hq.symm⟩⟩
   have hev_l : ∀ q r, r ∈ evalOracle x .left q ↔ r = q.unpair.1 := fun _ _ => Part.mem_some_iff
   have hev_o : ∀ r w, w ∈ evalOracle x .oracle r ↔ w = cond (x r) 1 0 :=
    fun _ _ => Part.mem_some_iff
   have hev_s : ∀ w z, z ∈ evalOracle x .succ w ↔ z = w + 1 := fun _ _ => Part.mem_some_iff
   simp only [hpr, hev_l, hev_o, hev_s, Part.mem_bind_iff, Part.mem_some_iff]
   exact ⟨fun ⟨_, ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, hu⟩ =>
    ⟨t, ht, by rw [Nat.unpair_pair] at hu; cases hx : x n <;> simp [hx] at hu ⊢ <;> omega⟩,
    fun ⟨t, ht, hu⟩ => ⟨cond (x n) 1 0,
     ⟨n, ⟨Nat.pair n t, ⟨t, ht, rfl⟩, by simp [Nat.unpair_pair]⟩, rfl⟩,
     by cases hx : x n <;> simp [hx] at hu ⊢ <;> omega⟩⟩
  rw [heq_part, Part.mem_bind_iff, ← hdom_iff, Part.dom_iff_mem]
  exact ⟨fun ⟨t, ht, hv⟩ => ⟨⟨t, ht⟩, by simpa using hv⟩,
   fun ⟨⟨t, ht⟩, hv⟩ => ⟨t, ht, by simp [hv]⟩⟩
 refine ⟨g, hg, hginj, fun m hm x n => ?_, fun m hnm ⟨f, hf⟩ => hnm ?_⟩
 · have hall : ∀ s, ∃ w, b (m, (s, w)) = true := fun s => by
    rcases (hRQ m).mp hm s with ⟨w, hw⟩; exact ⟨w, (hbiff _).mp hw⟩
   have hself : ∀ s, IsNthEmission (mach m) x s s :=
    isNEE fun s => ⟨x s, (heval_mach m x s _).mpr ⟨hall s, rfl⟩⟩
   simp only [g, decodeOracle_encodeOracle_bijection.1, Homeomorph.refl_apply]
   exact ⟨n, hself n, fun s hs => isNEA (hself n) s (Nat.lt_succ_of_lt hs),
    (heval_mach m x n _).mpr ⟨hall n, rfl⟩⟩
 · rw [hRQ m]; intro a; simp only [g, decodeOracle_encodeOracle_bijection.1] at hf
   rcases hf (fun _ => false) (a + 1) with ⟨t, hnt, _⟩
   have hat : a < t := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (isNEG hnt)
   rcases isNEA hnt a (Nat.lt_succ_of_lt hat) with ⟨v, hv, _⟩
   rcases ((heval_mach m _ a v).mp hv).1 with ⟨w, hw⟩
   exact ⟨w, (hbiff _).mpr hw⟩

/-- Exact `Pi^0_2`-completeness of totality, injectivity, surjectivity, and defining a homeomorphism
for effective Cantor maps (confirming and sharpening the `Pi^0_2` index-set upper bounds). -/
theorem effectiveCantorHomeo_pi02_complete :
    IsPi02Complete EffectiveCantorTotal ∧
      IsPi02Complete EffectiveCantorInjective ∧
      IsPi02Complete EffectiveCantorSurjective ∧
      IsPi02Complete EffectiveCantorHomeo := by
 have hHomeoPi : IsPi02 EffectiveCantorHomeo := by
  rcases isP0A isP0E1 isP0E2 with
   ⟨R, hR, hiff⟩
  refine ⟨R, hR, fun e => ?_⟩
  rw [EffectiveCantorHomeo, exists_definesCantorHomeo_iff_bijective, ← hiff e]
  refine ⟨fun ⟨f, hf, hi, hs⟩ => ⟨⟨f, hf, hi⟩, ⟨f, hf, hs⟩⟩,
   fun ⟨⟨f₁, hf₁, hi⟩, ⟨f₂, hf₂, hs⟩⟩ =>
    ⟨f₁, hf₁, hi, deCMU hf₁ hf₂ ▸ hs⟩⟩
 refine ⟨⟨isP0E, fun Q hQ => ?_⟩, ⟨isP0E1, fun Q hQ => ?_⟩, ⟨isP0E2, fun Q hQ => ?_⟩,
  ⟨hHomeoPi, fun Q hQ => ?_⟩⟩
 · rcases pi0OO hQ with ⟨g, hg, _, hY, hN⟩
   exact ⟨g, hg.to_comp, fun m => ⟨fun hm => ⟨_, hY m hm⟩,
    fun ht => by_contra fun hnm => hN m hnm ht⟩⟩
 · rcases pi0OO hQ with ⟨g, hg, _, hY, hN⟩
   exact ⟨g, hg.to_comp, fun m => ⟨fun hm => ⟨_, hY m hm, Function.injective_id⟩,
    fun ⟨f, hf, _⟩ => by_contra fun hnm => hN m hnm ⟨f, hf⟩⟩⟩
 · rcases pi0OO hQ with ⟨g, hg, _, hY, hN⟩
   exact ⟨g, hg.to_comp, fun m => ⟨fun hm => ⟨_, hY m hm, Function.surjective_id⟩,
    fun ⟨f, hf, _⟩ => by_contra fun hnm => hN m hnm ⟨f, hf⟩⟩⟩
 · rcases pi0OO hQ with ⟨g, hg, _, hY, hN⟩
   exact ⟨g, hg.to_comp, fun m => ⟨fun hm => ⟨Homeomorph.refl _, hY m hm⟩,
    fun ⟨f, hf⟩ => by_contra fun hnm => hN m hnm ⟨f, hf⟩⟩⟩

private lemma isS0E : IsSigma03 EffectiveCantorComputableIso := by
 have hH : IsPi02 EffectiveCantorHomeo := effectiveCantorHomeo_pi02_complete.2.2.2.1
 let conjChk : ℕ × (ℕ × ℕ) → Bool := fun q =>
  let e₁ := q.1.unpair.1.unpair.1
  let e₂ := q.1.unpair.1.unpair.2
  let e₃ := q.1.unpair.2
  let u : List Bool := (Encodable.decode (α := List Bool) q.2.1.unpair.1).getD []
  let n := q.2.1.unpair.2
  let K := q.2.2.unpair.1
  let M := q.2.2.unpair.2
  let xPref := (List.range K).map fun i => paBL u i
  match emPB K xPref e₁ M, emPB K xPref e₃ M with
  | some v₁, some v₃ =>
   match emNB M v₁ e₃ n, emNB M v₃ e₂ n with
   | some b₁, some b₂ => b₁ == b₂
   | _, _ => false
  | _, _ => false
 have hconjP : Primrec conjChk := by
  have he1 := (Primrec.fst.comp Primrec.unpair).comp
   ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)))
  have he2 := (Primrec.snd.comp Primrec.unpair).comp
   ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)))
  have he3 := (Primrec.snd.comp Primrec.unpair).comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
  have hu : Primrec (fun q : ℕ × (ℕ × ℕ) =>
   (Encodable.decode (α := List Bool) q.2.1.unpair.1).getD []) :=
   Primrec.option_getD.comp (Primrec.decode.comp ((Primrec.fst.comp Primrec.unpair).comp
     (Primrec.fst.comp Primrec.snd)))
    (Primrec.const [])
  have hn := (Primrec.snd.comp Primrec.unpair).comp
   (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  have hK := (Primrec.fst.comp Primrec.unpair).comp
   (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  have hM := (Primrec.snd.comp Primrec.unpair).comp
   (Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  have hxP : Primrec (fun q : ℕ × (ℕ × ℕ) =>
   (List.range q.2.2.unpair.1).map fun i =>
    paBL ((Encodable.decode (α := List Bool) q.2.1.unpair.1).getD []) i) :=
   Primrec.list_map (Primrec.list_range.comp hK)
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hu.comp Primrec.fst) Primrec.snd)
     (Primrec.const false)).to₂
  have hp1 := prEPB.comp (Primrec.pair (Primrec.pair hK hxP) (Primrec.pair he1 hM))
  have hp3 := prEPB.comp (Primrec.pair (Primrec.pair hK hxP) (Primrec.pair he3 hM))
  have heqOpt : Primrec₂ (fun o₁ o₂ : Option Bool =>
   match o₁, o₂ with
   | some b₁, some b₂ => b₁ == b₂
   | _, _ => false) :=
   (Primrec.option_casesOn (Primrec.fst (α := Option Bool) (β := Option Bool)) (Primrec.const false)
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
     (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).of_eq
    fun p => by rcases p with ⟨o₁, o₂⟩; cases o₁ <;> cases o₂ <;> rfl
  refine (Primrec.option_casesOn hp1 (Primrec.const false)
   (Primrec.option_casesOn (hp3.comp Primrec.fst) (Primrec.const false) (heqOpt.comp
     (prENB.comp (Primrec.pair (Primrec.pair ((hM.comp Primrec.fst).comp Primrec.fst)
       (Primrec.snd.comp Primrec.fst))
      (Primrec.pair ((he3.comp Primrec.fst).comp Primrec.fst)
       ((hn.comp Primrec.fst).comp Primrec.fst))))
     (prENB.comp (Primrec.pair (Primrec.pair ((hM.comp Primrec.fst).comp Primrec.fst) Primrec.snd)
      (Primrec.pair ((he2.comp Primrec.fst).comp Primrec.fst)
       ((hn.comp Primrec.fst).comp Primrec.fst))))).to₂).to₂).of_eq fun q => by
   dsimp only [conjChk]
   cases emPB q.2.2.unpair.1 ((List.range q.2.2.unpair.1).map (fun i =>
     paBL ((Encodable.decode (α :=
       List Bool) q.2.1.unpair.1).getD []) i)) q.1.unpair.1.unpair.1 q.2.2.unpair.2 <;>
    cases emPB q.2.2.unpair.1 ((List.range q.2.2.unpair.1).map (fun i =>
      paBL ((Encodable.decode (α :=
        List Bool) q.2.1.unpair.1).getD []) i)) q.1.unpair.2 q.2.2.unpair.2 <;> rfl
 have hpull : ∀ (sel : ℕ → ℕ), Primrec sel → IsPi02 (fun z => EffectiveCantorHomeo (sel z)) :=
  fun sel hsel => by
   rcases hH with ⟨R, hR, hRH⟩
   rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
   exact ⟨fun q => b (sel q.1, q.2) = true, coPIB.mpr ⟨_, hb.comp (Computable.pair
     (hsel.to_comp.comp Computable.fst) Computable.snd), fun _ => Iff.rfl⟩,
    fun z => by simp only [hRH (sel z), hbiff]⟩
 have h1 := hpull (fun z => z.unpair.1.unpair.1)
  ((Primrec.fst.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair))
 have h2 := hpull (fun z => z.unpair.1.unpair.2)
  ((Primrec.snd.comp Primrec.unpair).comp (Primrec.fst.comp Primrec.unpair))
 have h3 := hpull (fun z => z.unpair.2) (Primrec.snd.comp Primrec.unpair)
 have h4 : IsPi02 (fun z => ∀ a, ∃ b, conjChk (z, (a, b)) = true) := ⟨fun q => conjChk q = true,
   coPIB.mpr ⟨conjChk, hconjP.to_comp, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
 rcases isP0A (isP0A h1 h2) (isP0A h3 h4) with ⟨R, hR, hRiff⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 have hmap : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (Nat.pair q.1.1 q.1.2, q.2)) :=
  Primrec.pair (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
   Primrec.snd
 refine ⟨fun q => b (Nat.pair q.1.1 q.1.2, q.2) = true,
  coPIB.mpr ⟨_, hb.comp hmap.to_comp, fun _ => Iff.rfl⟩, fun p => ?_⟩
 have hrange_bp : ∀ (x : ℕ → Bool) (K : ℕ),
  ((List.range K).map fun i => x i) = boolPrefix x K := fun x K => by
  induction K with
  | zero => rfl
  | succ K ih => simp [List.range_succ, boolPrefix, ih]
 simp only [← hbiff, ← hRiff, Nat.unpair_pair]; constructor
 · rintro ⟨f₁, f₂, φ, hf₁, hf₂, ⟨e₃, hφ⟩, hconj⟩
   refine ⟨e₃, ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, ⟨φ, hφ⟩, fun a => ?_⟩
   let u : List Bool := (Encodable.decode (α := List Bool) a.unpair.1).getD []
   let n := a.unpair.2
   let x := paBL u
   rcases emNBC (n := n) hφ (x := f₁ x) with ⟨M₁, hM₁⟩
   rcases emNBC (n := n) hf₂ (x := φ x) with ⟨M₂, hM₂⟩
   let M := max M₁ M₂
   rcases emPBC hf₁ M (x := x) with ⟨K₁, hK₁⟩
   rcases emPBC hφ M (x := x) with ⟨K₃, hK₃⟩
   let K := max K₁ K₃
   refine ⟨Nat.pair K M, ?_⟩
   simp only [conjChk, Nat.unpair_pair, hrange_bp]
   change (match emPB K (boolPrefix x K) p.unpair.1 M,
    emPB K (boolPrefix x K) e₃ M with
    | some v₁, some v₃ =>
     match emNB M v₁ e₃ n, emNB M v₃ p.unpair.2 n with
     | some b₁, some b₂ => b₁ == b₂
     | _, _ => false
    | _, _ => false) = true
   rw [hK₁ K (le_max_left _ _), hK₃ K (le_max_right _ _)]; dsimp only
   rw [hM₁ M (le_max_left _ _), hM₂ M (le_max_right _ _), hconj x]; exact beq_self_eq_true _
 · rintro ⟨e₃, ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, ⟨φ, hφ⟩, hall⟩
   refine ⟨f₁, f₂, φ, hf₁, hf₂, ⟨e₃, hφ⟩, fun x => ?_⟩
   have heq := paBLD (φ.continuous.comp f₁.continuous)
    (f₂.continuous.comp φ.continuous) fun u => funext fun n => by
    rcases hall (Nat.pair (Encodable.encode u) n) with ⟨KM, hKM⟩
    simp only [conjChk, Nat.unpair_pair, Encodable.encodek, Option.getD_some, hrange_bp] at hKM
    set K := KM.unpair.1
    set M := KM.unpair.2
    cases hp1 : emPB K (boolPrefix (paBL u) K) p.unpair.1 M with
    | none => simp [hp1] at hKM
    | some v₁ =>
     cases hp3 : emPB K (boolPrefix (paBL u) K) e₃ M with
     | none => simp [hp1, hp3] at hKM
     | some v₃ =>
      simp only [hp1, hp3] at hKM; rw [emPBS hf₁ hp1, emPBS hφ hp3] at hKM
      cases hb1 : emNB M (boolPrefix (f₁ (paBL u)) M) e₃ n with
      | none => simp [hb1] at hKM
      | some b₁ =>
       cases hb2 : emNB M (boolPrefix (φ (paBL u)) M) p.unpair.2 n with
       | none => simp [hb1, hb2] at hKM
       | some b₂ =>
        simp only [hb1, hb2] at hKM
        rcases emNBS hb1 with ⟨t₁, _, hnt₁, hemt₁⟩
        rcases emNBS hb2 with ⟨t₂, _, hnt₂, hemt₂⟩
        rcases hφ (f₁ (paBL u)) n with ⟨t₁', hnt₁', hemt₁'⟩
        rcases hf₂ (φ (paBL u)) n with ⟨t₂', hnt₂', hemt₂'⟩
        have e1 : b₁ = φ (f₁ (paBL u)) n := orEAU (isNEU hnt₁ hnt₁' ▸ hemt₁) hemt₁'
        have e2 : b₂ = f₂ (φ (paBL u)) n := orEAU (isNEU hnt₂ hnt₂' ▸ hemt₂) hemt₂'
        dsimp only [Function.comp_def]; rw [← e1, ← e2]; exact eq_of_beq hKM
   exact congrFun heq x
private def boLI : List Bool → ℕ
 | [] => 0
 | b :: bs => cond b 1 0 + 2 * boLI bs
private lemma prBLI : Primrec boLI := by
 have hrev : Primrec (fun l : List Bool =>
  l.reverse.foldl (fun acc b => cond b 1 0 + 2 * acc) 0) :=
  Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) (Primrec.nat_add.comp
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))).to₂
 refine hrev.of_eq fun l => ?_
 induction l with
 | nil => rfl
 | cons b bs ih => simp [List.reverse_cons, boLI, ← ih]
private lemma boLIL : ∀ l : List Bool, boLI l < 2 ^ l.length
 | [] => by simp [boLI]
 | b :: bs => by
  have ih := boLIL bs
  simp only [boLI, List.length_cons, Nat.pow_succ]
  cases b <;> simp <;> omega
private lemma boLII : ∀ {u v : List Bool}, u.length = v.length → boLI u = boLI v → u = v
 | [], [], _, _ => rfl
 | b₁ :: u, b₂ :: v, hl, hi => by
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl; simp only [boLI] at hi
  have h1 : boLI u < 2 ^ v.length := hl ▸ boLIL u
  have h2 : boLI v < 2 ^ v.length := boLIL v
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | (simp only [cond] at hi; omega)
  subst hb
  exact congrArg (b₁ :: ·) (boLII hl (by cases b₁ <;> simp [cond] at hi <;> omega))
private def deTE (code : ℕ) : ℕ × List (List Bool) :=
  (code.unpair.1, (Encodable.decode (α := List (List Bool)) code.unpair.2).getD [])
private def apBT (tab : List (List Bool)) (u : List Bool) : List Bool := (tab[boLI u]?).getD []
private def vaSB (n c₀ c₁ : ℕ) : Bool :=
 let (m₀, t₀) := deTE c₀
 let (m₁, t₁) := deTE c₁
 !Nat.blt m₁ m₀ && (alBL m₀).all (fun u => Nat.beq (apBT t₀ u).length n) &&
  (alBL m₁).all (fun v =>
   Nat.beq (apBT t₁ v).length (n + 1) && ((apBT t₁ v).take n == apBT t₀ (v.take m₀)))
private def vaIB (n cOut cIn : ℕ) : Bool :=
 let (_, tOut) := deTE cOut
 let (mIn, tIn) := deTE cIn
 !Nat.blt mIn n &&
  (alBL mIn).all fun w =>
   apBT tOut (apBT tIn w) == w.take n
private def vaHA (pref : List ℕ) (n : ℕ) : Bool :=
 let cPhi0 := (pref[2 * n]?).getD 0
 let cPhi1 := (pref[2 * (n + 1)]?).getD 0
 let cPsi0 := (pref[2 * n + 1]?).getD 0
 let cPsi1 := (pref[2 * (n + 1) + 1]?).getD 0
 let mPhi0 := cPhi0.unpair.1
 let mPsi0 := cPsi0.unpair.1
 let bnd := max (2 * (n + 1) + 2) (max (2 * mPsi0 + 1) (2 * mPhi0 + 2))
 if Nat.blt pref.length bnd then false
 else
  vaSB n cPhi0 cPhi1 && vaSB n cPsi0 cPsi1 && vaIB n cPsi0 ((pref[2 * mPsi0]?).getD 0) &&
   vaIB n cPhi0 ((pref[2 * mPhi0 + 1]?).getD 0)
private lemma prDTE : Primrec deTE := Primrec.pair (Primrec.fst.comp Primrec.unpair)
  (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
   (Primrec.const []))
private lemma prABT : Primrec₂ apBT := Primrec.option_getD.comp
  (Primrec.list_getElem?.comp Primrec.fst (prBLI.comp Primrec.snd))
  (Primrec.const [])
private lemma prVHA : Primrec₂ vaHA := by
 have hvStep : Primrec (fun q : ℕ × (ℕ × ℕ) => vaSB q.1 q.2.1 q.2.2) := by
  have hn := Primrec.fst (α := ℕ) (β := ℕ × ℕ)
  have hd0 : Primrec (fun q : ℕ × (ℕ × ℕ) => deTE q.2.1) :=
    prDTE.comp (Primrec.fst.comp Primrec.snd)
  have hd1 : Primrec (fun q : ℕ × (ℕ × ℕ) => deTE q.2.2) :=
    prDTE.comp (Primrec.snd.comp Primrec.snd)
  have hm0 := Primrec.fst.comp hd0
  have ht0 := Primrec.snd.comp hd0
  have hm1 := Primrec.fst.comp hd1
  have ht1 := Primrec.snd.comp hd1
  have hc1 := Primrec.not.comp (prNB1.comp hm1 hm0)
  have hc2 := prLA (prABL.comp hm0) (prNB.comp
    (Primrec.list_length.comp (prABT.comp (ht0.comp Primrec.fst) Primrec.snd))
    (hn.comp Primrec.fst)).to₂
  have hap1 := prABT.comp (ht1.comp Primrec.fst) Primrec.snd
  have hap0 := prABT.comp (ht0.comp Primrec.fst)
   (Primrec.list_take.comp (hm0.comp Primrec.fst) Primrec.snd)
  have hc3 := prLA (prABL.comp hm1) (Primrec.and.comp (prNB.comp (Primrec.list_length.comp hap1)
     (Primrec.succ.comp (hn.comp Primrec.fst)))
    (prBLB.comp (Primrec.list_take.comp (hn.comp Primrec.fst) hap1) hap0)).to₂
  exact Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3
 have hvInv : Primrec (fun q : ℕ × (ℕ × ℕ) => vaIB q.1 q.2.1 q.2.2) := by
  have hn := Primrec.fst (α := ℕ) (β := ℕ × ℕ)
  have hdO : Primrec (fun q : ℕ × (ℕ × ℕ) => deTE q.2.1) :=
    prDTE.comp (Primrec.fst.comp Primrec.snd)
  have hdI : Primrec (fun q : ℕ × (ℕ × ℕ) => deTE q.2.2) :=
    prDTE.comp (Primrec.snd.comp Primrec.snd)
  have htO := Primrec.snd.comp hdO
  have hmI := Primrec.fst.comp hdI
  have htI := Primrec.snd.comp hdI
  have hap := prABT.comp (htO.comp Primrec.fst) (prABT.comp (htI.comp Primrec.fst) Primrec.snd)
  exact Primrec.and.comp (Primrec.not.comp (prNB1.comp hmI hn)) (prLA (prABL.comp hmI)
    (prBLB.comp hap (Primrec.list_take.comp (hn.comp Primrec.fst) Primrec.snd)).to₂)
 have hget : ∀ (f : List ℕ × ℕ → ℕ), Primrec f → Primrec (fun q : List ℕ × ℕ =>
  (q.1[f q]?).getD 0) := fun _ hf =>
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst hf) (Primrec.const 0)
 have h2n := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd (α := List ℕ) (β := ℕ))
 have h2n1 := Primrec.succ.comp h2n
 have h2np := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.snd (α :=
   List ℕ) (β := ℕ)))
 have h2np1 := Primrec.succ.comp h2np
 have hcPhi0 := hget _ h2n
 have hcPhi1 := hget _ h2np
 have hcPsi0 := hget _ h2n1
 have hcPsi1 := hget _ h2np1
 have hmPhi0 := (Primrec.fst.comp Primrec.unpair).comp hcPhi0
 have hmPsi0 := (Primrec.fst.comp Primrec.unpair).comp hcPsi0
 have hb1 := Primrec.succ.comp h2np1
 have hb2 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hmPsi0)
 have hb3 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hmPhi0) (Primrec.const 2)
 have hbnd := Primrec.nat_max.comp hb1 (Primrec.nat_max.comp hb2 hb3)
 have hcPhiM := hget _ (Primrec.nat_mul.comp (Primrec.const 2) hmPsi0)
 have hcPsiM := hget _ (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hmPhi0))
 have hbody := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (hvStep.comp (Primrec.pair Primrec.snd (Primrec.pair hcPhi0 hcPhi1)))
    (hvStep.comp (Primrec.pair Primrec.snd (Primrec.pair hcPsi0 hcPsi1))))
   (hvInv.comp (Primrec.pair Primrec.snd (Primrec.pair hcPsi0 hcPhiM))))
  (hvInv.comp (Primrec.pair Primrec.snd (Primrec.pair hcPhi0 hcPsiM)))
 exact ((prI (prNB1.comp (Primrec.list_length.comp Primrec.fst) hbnd)
  (Primrec.const false) hbody).of_eq fun _ => rfl).to₂
private lemma enCM (φ : (ℕ → Bool) → (ℕ → Bool)) (hφ : Continuous φ) : ∃ c : ℕ → ℕ, ∀ n : ℕ,
  vaSB n (c n) (c (n + 1)) = true ∧
  ∀ x : ℕ → Bool, apBT (deTE (c n)).2
   (boolPrefix x (deTE (c n)).1) = boolPrefix (φ x) n := by
 have hmod : ∀ n : ℕ, ∃ m : ℕ, ∀ x y : ℕ → Bool,
  (∀ i < m, x i = y i) → boolPrefix (φ x) n = boolPrefix (φ y) n := fun n => by
  have hpt : ∀ x : ℕ → Bool, ∃ k : ℕ, ∀ y : ℕ → Bool,
   (∀ i < k, y i = x i) → boolPrefix (φ y) n = boolPrefix (φ x) n := fun x => by
   induction n with
   | zero => exact ⟨0, fun _ _ => rfl⟩
   | succ n ih =>
    rcases ih with ⟨k₁, hk₁⟩
    have hc := ((continuous_apply n).comp hφ).continuousAt (x := x)
    rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure] at hc
    change {y : ℕ → Bool | φ y n = φ x n} ∈ nhds x at hc; rw [nhds_pi, Filter.mem_pi'] at hc
    rcases hc with ⟨I, t, ht, hsub⟩
    let k₂ := I.sup (· + 1)
    refine ⟨max k₁ k₂, fun y hy => ?_⟩
    have heq : φ y n = φ x n := hsub fun i hi => by
     rw [hy i (lt_of_lt_of_le (Nat.lt_succ_self i)
      (le_trans (Finset.le_sup (f := (· + 1)) hi) (le_max_right _ _)))]
     exact mem_of_mem_nhds (ht i)
    simp [boolPrefix, hk₁ y fun i hi => hy i (lt_of_lt_of_le hi (le_max_left _ _)), heq]
  choose k hk using hpt
  rcases isCompact_univ.elim_finite_subcover (fun x => {y : ℕ → Bool | ∀ i < k x,
    y i = x i}) (fun x => isOC x (k x))
   (fun x _ => Set.mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩) with ⟨s, hs⟩
  refine ⟨s.sup k, fun x y hxy => ?_⟩
  have hm := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hm
  rcases hm with ⟨z, hzs, hxz⟩
  have hkzs : k z ≤ s.sup k := Finset.le_sup hzs
  rw [hk z x hxz, hk z y fun i hi => (hxy i (lt_of_lt_of_le hi hkzs)).symm.trans (hxz i hi)]
 choose m₀ hm₀ using hmod
 let m : ℕ → ℕ := fun n => Nat.rec (m₀ 0) (fun k prev => max prev (m₀ (k + 1))) n
 have hm_mono : ∀ n, m n ≤ m (n + 1) := fun n => le_max_left _ _
 have hm_spec : ∀ n (x y : ℕ → Bool), (∀ i < m n, x i = y i) →
  boolPrefix (φ x) n = boolPrefix (φ y) n := by
  intro n; cases n with
  | zero => exact hm₀ 0
  | succ k =>
   intro x y h
   exact hm₀ (k + 1) x y fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))
 let tab : ℕ → List (List Bool) := fun n =>
  (List.range (2 ^ m n)).map fun idx =>
   match (alBL (m n)).find? (fun u => Nat.beq (boLI u) idx) with
   | some u => boolPrefix (φ (paBL u)) n
   | none => []
 have htab_app : ∀ n (u : List Bool), u.length = m n →
  apBT (tab n) u = boolPrefix (φ (paBL u)) n := fun n u hu => by
  have hlt : boLI u < 2 ^ m n := hu ▸ boLIL u
  simp only [apBT, tab, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
   Option.getD_some]
  have hmem : u ∈ alBL (m n) := meABL.mpr hu
  rcases Option.isSome_iff_exists.mp ((List.find?_isSome (p :=
    fun w => Nat.beq (boLI w) (boLI u))).mpr ⟨u, hmem, Nat.beq_refl _⟩) with
   ⟨u', hu'⟩
  have hu'_mem : u' ∈ alBL (m n) := List.mem_of_find?_eq_some hu'
  have hu'_idx : boLI u' = boLI u :=
   (naBET _ _).mp (List.find?_some (p := fun w => Nat.beq (boLI w) (boLI u)) hu')
  have heq : u' = u := boLII ((meABL.mp hu'_mem).trans hu.symm) hu'_idx
  simp [hu', heq]
 have hbp_take : ∀ (y : ℕ → Bool) {a b : ℕ}, a ≤ b →
  (boolPrefix y b).take a = boolPrefix y a := fun y {a b} hab => by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take]
  by_cases hi : i < a
  · simp [hi, boPGE? y hi, boPGE? y (lt_of_lt_of_le hi hab)]
  · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
 let c : ℕ → ℕ := fun n => Nat.pair (m n) (Encodable.encode (tab n))
 have hc_app : ∀ n (x : ℕ → Bool), apBT (deTE (c n)).2 (boolPrefix x (deTE (c n)).1) =
   boolPrefix (φ x) n := fun n x => by
  simp only [c, deTE, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  rw [htab_app n _ (boPL x (m n))]
  refine hm_spec n _ x fun i hi => ?_
  simp [paBL, boPGE? x hi]
 refine ⟨c, fun n => ⟨?_, hc_app n⟩⟩
 have hnlt : Nat.blt (m (n + 1)) (m n) = false := by
  cases h : Nat.blt (m (n + 1)) (m n); · rfl
  have := (naBET1 _ _).mp h
  have := hm_mono n; omega
 simp only [vaSB, c, deTE, Nat.unpair_pair, Encodable.encodek,
  Option.getD_some, hnlt, Bool.not_false, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
 refine ⟨fun u hu => ?_, fun v hv => ?_⟩
 · rw [htab_app n u (meABL.mp hu), boPL, Nat.beq_refl]
 · have hlv : v.length = m (n + 1) := meABL.mp hv
   have hlt : (v.take (m n)).length = m n := by simp [hlv, hm_mono n]
   rw [htab_app (n + 1) v hlv, htab_app n (v.take (m n)) hlt, boPL, Nat.beq_refl,
    hbp_take _ (Nat.le_succ n), beq_iff_eq]
   refine ⟨rfl, ?_⟩
   refine hm_spec n _ _ fun i hi => ?_
   have hi1 : i < v.length := hlv ▸ lt_of_lt_of_le hi (hm_mono n)
   simp [paBL, hi, List.getElem?_eq_getElem hi1]
private lemma enDHI (h : ℕ → ℕ) (hvalid : ∀ n : ℕ, ∃ B : ℕ, vaHA (seqPrefix h B) n = true) :
 ∃ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ (n : ℕ) (x : ℕ → Bool), apBT (deTE (h (2 * n))).2
   (boolPrefix x (deTE (h (2 * n))).1) = boolPrefix (φ x) n := by
 have hstep : ∀ n : ℕ, vaSB n (h (2 * n)) (h (2 * (n + 1))) = true ∧
  vaSB n (h (2 * n + 1)) (h (2 * (n + 1) + 1)) = true ∧
  vaIB n (h (2 * n + 1)) (h (2 * (h (2 * n + 1)).unpair.1)) = true ∧
  vaIB n (h (2 * n)) (h (2 * (h (2 * n)).unpair.1 + 1)) = true := fun n => by
  rcases hvalid n with ⟨B, hB⟩
  unfold vaHA at hB; rw [sePL] at hB
  set cPhi0 := ((seqPrefix h B)[2 * n]?).getD 0
  set cPsi0 := ((seqPrefix h B)[2 * n + 1]?).getD 0
  set bnd := max (2 * (n + 1) + 2) (max (2 * cPsi0.unpair.1 + 1) (2 * cPhi0.unpair.1 + 2))
  cases hlt : Nat.blt B bnd
  · have hle : bnd ≤ B := by by_contra hn; rw [(naBET1 B bnd).mpr (by omega)] at hlt; cases hlt
    have hb1 : 2 * (n + 1) + 2 ≤ B := le_trans (le_max_left _ _) hle
    have he0 : cPhi0 = h (2 * n) := by simp [cPhi0, sePGE? h (show 2 * n < B by omega)]
    have he1 : cPsi0 = h (2 * n + 1) := by simp [cPsi0, sePGE? h (show 2 * n + 1 < B by omega)]
    have hb2 : 2 * (h (2 * n + 1)).unpair.1 < B := by
     have : 2 * cPsi0.unpair.1 + 1 ≤ B :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
     rw [he1] at this; omega
    have hb3 : 2 * (h (2 * n)).unpair.1 + 1 < B := by
     have : 2 * cPhi0.unpair.1 + 2 ≤ B :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
     rw [he0] at this; omega
    have hn1 : 2 * (n + 1) < B := by omega
    have hn2 : 2 * (n + 1) + 1 < B := by omega
    dsimp only at hB
    rw [if_neg (by rw [hlt]; exact Bool.false_ne_true)] at hB
    simp only [he0, he1, sePGE? h hn1, sePGE? h hn2, sePGE? h hb2, sePGE? h hb3, Option.getD_some,
     Bool.and_eq_true] at hB
    exact ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩
  · dsimp only at hB; rw [if_pos hlt] at hB; cases hB
 let buildMap : (ℕ → ℕ) → (ℕ → Bool) → (ℕ → Bool) := fun c x n =>
  ((apBT (deTE (c (n + 1))).2 (boolPrefix x (deTE (c (n + 1))).1))[n]?).getD false
 have hbuild : ∀ (c : ℕ → ℕ), (∀ n, vaSB n (c n) (c (n + 1)) = true) →
  Continuous (buildMap c) ∧ ∀ (n : ℕ) (x : ℕ → Bool), apBT (deTE (c n)).2
    (boolPrefix x (deTE (c n)).1) = boolPrefix (buildMap c x) n := by
  intro c hc
  have hprops : ∀ n, (deTE (c n)).1 ≤ (deTE (c (n + 1))).1 ∧
   (∀ u : List Bool, u.length = (deTE (c n)).1 → (apBT (deTE (c n)).2 u).length = n) ∧
   (∀ v : List Bool, v.length = (deTE (c (n + 1))).1 → (apBT (deTE (c (n + 1))).2 v).take n =
     apBT (deTE (c n)).2 (v.take (deTE (c n)).1)) :=
   fun n => by
    have hv := hc n
    simp only [vaSB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
     Nat.beq_eq, beq_iff_eq] at hv
    refine ⟨?_, fun u hu => hv.1.2 u (meABL.mpr hu), fun v hv' => (hv.2 v (meABL.mpr hv')).2⟩
    by_contra hn
    rw [(naBET1 _ _).mpr (by omega)] at hv; cases hv.1.1
  have hcont : Continuous (buildMap c) :=
   continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => by
    rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
    refine Filter.mem_of_superset ((isOC x (deTE (c (n + 1))).1).mem_nhds fun _ _ => rfl)
     fun y hy => ?_
    change buildMap c y n = buildMap c x n; dsimp only [buildMap]; rw [boPEO hy]
  refine ⟨hcont, fun n x => ?_⟩
  induction n with
  | zero =>
   rw [boolPrefix, List.eq_nil_iff_length_eq_zero]; exact (hprops 0).2.1 _ (boPL x _)
  | succ n ih =>
   set w := apBT (deTE (c (n + 1))).2 (boolPrefix x (deTE (c (n + 1))).1)
   have hlen : w.length = n + 1 := (hprops (n + 1)).2.1 _ (boPL x _)
   have htake : w.take n = boolPrefix (buildMap c x) n := by
    have ht := (hprops n).2.2 _ (boPL x _)
    have hbp : (boolPrefix x (deTE (c (n + 1))).1).take
     (deTE (c n)).1 = boolPrefix x (deTE (c n)).1 := by
     refine List.ext_getElem? fun i => ?_
     rw [List.getElem?_take]
     by_cases hi : i < (deTE (c n)).1
     · simp [hi, boPGE? x hi, boPGE? x (lt_of_lt_of_le hi (hprops n).1)]
     · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
    rw [hbp, ih] at ht; exact ht
   refine List.ext_getElem? fun i => ?_
   by_cases hi : i < n
   · have := congrArg (fun l => l[i]?) htake
     have hlen : i < (boolPrefix (buildMap c x) n).length := by rw [boPL]; exact hi
     rw [List.getElem?_take, if_pos hi] at this
     rw [boolPrefix, List.getElem?_append_left hlen, this]
   · by_cases heq : i = n
     · rw [heq]
       have hlt : n < w.length := by omega
       simp [boolPrefix, boPL, buildMap, w, List.getElem?_eq_getElem hlt]
     · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [boPL]; omega)]
 rcases hbuild (fun n => h (2 * n)) (fun n => (hstep n).1) with ⟨hφc, hφs⟩
 rcases hbuild (fun n => h (2 * n + 1)) (fun n => (hstep n).2.1) with ⟨hψc, hψs⟩
 let φ := buildMap (fun n => h (2 * n))
 let ψ := buildMap (fun n => h (2 * n + 1))
 have hlinv : Function.LeftInverse ψ φ := fun x => funext fun i => by
  have hv := (hstep (i + 1)).2.2.1
  simp only [vaIB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hv
  set mIn := (deTE (h (2 * (h (2 * (i + 1) + 1)).unpair.1))).1
  have hge : i + 1 ≤ mIn := by by_contra hn; rw [(naBET1 _ _).mpr (by omega)] at hv; cases hv.1
  have hinst := hv.2 (boolPrefix x mIn) (meABL.mpr (boPL x mIn))
  have hmid : apBT (deTE (h (2 * (h (2 * (i + 1) + 1)).unpair.1))).2
   (boolPrefix x mIn) = boolPrefix (φ x) (deTE (h (2 * (i + 1) + 1))).1 :=
   hφs (h (2 * (i + 1) + 1)).unpair.1 x
  rw [hmid, hψs (i + 1) (φ x)] at hinst
  have hgi := congrArg (fun l => l[i]?) hinst
  simpa [List.getElem?_take, Nat.lt_succ_self i, boPGE? _ (Nat.lt_succ_self i),
   boPGE? x (lt_of_lt_of_le (Nat.lt_succ_self i) hge)] using hgi
 have hrinv : Function.RightInverse ψ φ := fun x => funext fun i => by
  have hv := (hstep (i + 1)).2.2.2
  simp only [vaIB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hv
  set mIn := (deTE (h (2 * (h (2 * (i + 1))).unpair.1 + 1))).1
  have hge : i + 1 ≤ mIn := by by_contra hn; rw [(naBET1 _ _).mpr (by omega)] at hv; cases hv.1
  have hinst := hv.2 (boolPrefix x mIn) (meABL.mpr (boPL x mIn))
  have hmid : apBT (deTE (h (2 * (h (2 * (i + 1))).unpair.1 + 1))).2
   (boolPrefix x mIn) = boolPrefix (ψ x) (deTE (h (2 * (i + 1)))).1 :=
   hψs (h (2 * (i + 1))).unpair.1 x
  rw [hmid, hφs (i + 1) (ψ x)] at hinst
  have hgi := congrArg (fun l => l[i]?) hinst
  simpa [List.getElem?_take, Nat.lt_succ_self i, boPGE? _ (Nat.lt_succ_self i),
   boPGE? x (lt_of_lt_of_le (Nat.lt_succ_self i) hge)] using hgi
 exact ⟨⟨⟨φ, ψ, hlinv, hrinv⟩, hφc, hψc⟩, hφs⟩
private lemma enCMG (g : (ℕ → Bool) → (ℕ → Bool)) (hg : Continuous g) : ∃ c : ℕ → ℕ, ∀ n : ℕ,
  n ≤ (deTE (c n)).1 ∧
  vaSB n (c n) (c (n + 1)) = true ∧
  ∀ x : ℕ → Bool, apBT (deTE (c n)).2
   (boolPrefix x (deTE (c n)).1) = boolPrefix (g x) n := by
 rcases enCM g hg with ⟨c, hc⟩
 let bump : ℕ → ℕ := fun k =>
  let (m, t) := deTE (c k)
  let m' := max m k
  Nat.pair m' (Encodable.encode ((List.range (2 ^ m')).map fun idx =>
   match (alBL m').find? fun u => Nat.beq (boLI u) idx with
   | some u => apBT t (u.take m)
   | none => []))
 have hbump_m : ∀ k, (deTE (bump k)).1 = max (deTE (c k)).1 k :=
  fun k => by simp [bump, deTE, Nat.unpair_pair]
 have hbump_ap : ∀ k (u : List Bool), u.length = max (deTE (c k)).1 k → apBT (deTE (bump k)).2 u =
   apBT (deTE (c k)).2 (u.take (deTE (c k)).1) := by
  intro k u hu
  have hlt : boLI u < 2 ^ max (deTE (c k)).1 k := hu ▸ boLIL u
  simp only [bump, deTE, Nat.unpair_pair, Encodable.encodek, Option.getD_some,
   apBT, List.getElem?_map]
  rcases Option.isSome_iff_exists.mp
   ((List.find?_isSome (p := fun w => Nat.beq (boLI w) (boLI u))).mpr
    ⟨u, meABL.mpr hu, Nat.beq_refl _⟩) with ⟨u', hu'⟩
  have heq : u' = u := boLII ((meABL.mp (List.mem_of_find?_eq_some hu')).trans hu.symm)
   ((naBET _ _).mp (List.find?_some (p := fun w => Nat.beq (boLI w) (boLI u)) hu'))
  have hu'' : (alBL (max (c k).unpair.1 k)).find? (fun w => (boLI w).beq (boLI u)) = some u' := hu'
  have hlt' : boLI u < 2 ^ max (c k).unpair.1 k := hlt
  rw [List.getElem?_range hlt', Option.map_some, Option.getD_some]; rw [hu'', heq]
 have htake_bp : ∀ (x : ℕ → Bool) {a b : ℕ}, a ≤ b →
  (boolPrefix x b).take a = boolPrefix x a := fun x {a b} hab => by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take]
  by_cases hi : i < a
  · simp [hi, boPGE? x hi, boPGE? x (lt_of_lt_of_le hi hab)]
  · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
 have hbump_eq : ∀ k (x : ℕ → Bool), apBT (deTE (bump k)).2
   (boolPrefix x (deTE (bump k)).1) = boolPrefix (g x) k := fun k x => by
  rw [hbump_m, hbump_ap k _ (boPL _ _), htake_bp x (le_max_left _ _), (hc k).2 x]
 refine ⟨bump, fun k => ⟨by rw [hbump_m]; exact le_max_right _ _, ?_, hbump_eq k⟩⟩
 have hvs := (hc k).1
 unfold vaSB at hvs ⊢; simp only [Bool.and_eq_true, List.all_eq_true, meABL, Nat.beq_eq] at hvs ⊢
 have hmle : (deTE (c k)).1 ≤ (deTE (c (k + 1))).1 := by
  cases hbl : Nat.blt (deTE (c (k + 1))).1 (deTE (c k)).1
  · by_contra hn
    rw [(naBET1 _ _).mpr (by omega)] at hbl; cases hbl
  · simp [hbl] at hvs
 have hble : (deTE (bump k)).1 ≤ (deTE (bump (k + 1))).1 := by simp only [hbump_m]; omega
 refine ⟨⟨?_, fun u hu => ?_⟩, fun u hu => ?_⟩
 · cases hbl : Nat.blt (deTE (bump (k + 1))).1 (deTE (bump k)).1
   · rfl
   · have := (naBET1 _ _).mp hbl; omega
 · rw [hbump_m] at hu
   rw [hbump_ap k u hu, ← boPPB u, htake_bp _ (by rw [hu]; exact le_max_left _ _), (hc k).2, boPL]
 · have hu1 := hu; rw [hbump_m] at hu1
   have h1 : apBT (deTE (bump (k + 1))).2 u =
    boolPrefix (g (paBL u)) (k + 1) := by
    have hbp : u.take (deTE (c (k + 1))).1 =
     boolPrefix (paBL u) (deTE (c (k + 1))).1 := by
     conv_lhs => rw [← boPPB u]
     exact htake_bp _ (by rw [hu1]; exact le_max_left _ _)
    rw [hbump_ap (k + 1) u hu1, hbp, (hc (k + 1)).2]
   have h0 : apBT (deTE (bump k)).2
    (u.take (deTE (bump k)).1) = boolPrefix (g (paBL u)) k := by
    have htl : (u.take (deTE (bump k)).1).length =
     max (deTE (c k)).1 k := by rw [List.length_take, ← hbump_m]; omega
    have hbp : u.take (deTE (c k)).1 =
     boolPrefix (paBL u) (deTE (c k)).1 := by
     conv_lhs => rw [← boPPB u]
     exact htake_bp _ (by rw [hu1]; omega)
    rw [hbump_ap k _ htl, List.take_take, min_eq_left (by rw [hbump_m]; exact le_max_left _ _),
     hbp, (hc k).2]
   rw [h1, h0, boPL, htake_bp _ (Nat.le_succ k)]; exact ⟨rfl, beq_self_eq_true _⟩
private lemma vaIBO (n : ℕ) : ∀ (g₁ g₂ : (ℕ → Bool) → (ℕ → Bool)) (c₁ c₂ : ℕ → ℕ),
 Function.LeftInverse g₁ g₂ →
 n ≤ (c₁ n).unpair.1 →
 (∀ k, k ≤ (deTE (c₂ k)).1 ∧ ∀ x, apBT (deTE (c₂ k)).2
   (boolPrefix x (deTE (c₂ k)).1) = boolPrefix (g₂ x) k) →
 (∀ x, apBT (deTE (c₁ n)).2 (boolPrefix x (deTE (c₁ n)).1) = boolPrefix (g₁ x) n) →
 vaIB n (c₁ n) (c₂ (c₁ n).unpair.1) = true := by
 intro g₁ g₂ c₁ c₂ hli hn1 hc₂ hc₁
 set k := (c₁ n).unpair.1
 set mIn := (deTE (c₂ k)).1
 have hnm : n ≤ mIn := le_trans hn1 (hc₂ k).1
 have hnlt' : Nat.blt mIn n = false := by
  cases hc : Nat.blt mIn n; · rfl
  have := (naBET1 _ _).mp hc; omega
 unfold vaIB; rw [Bool.and_eq_true, List.all_eq_true]
 refine ⟨by dsimp only [mIn] at hnlt'; simp [hnlt'], fun w hw => beq_iff_eq.mpr ?_⟩
 have hlw : w.length = mIn := meABL.mp hw
 have hbw : boolPrefix (paBL w) mIn = w := hlw ▸ boPPB w
 rw [← hbw, (hc₂ k).2 (paBL w)]
 have hk_eq : k = (deTE (c₁ n)).1 := rfl
 rw [hk_eq, hc₁ (g₂ (paBL w)), hli (paBL w)]
 refine List.ext_getElem? fun i => ?_
 rw [List.getElem?_take]
 by_cases hi : i < n
 · have hiw : i < w.length := by omega
   rw [if_pos hi, boPGE? _ (lt_of_lt_of_le hi hnm), boPGE? _ hi]
 · rw [if_neg hi, List.getElem?_eq_none (by rw [boPL]; omega)]
private lemma exHC (φ : (ℕ → Bool) ≃ₜ (ℕ → Bool)) :
 ∃ h : ℕ → ℕ, (∀ n, ∃ B, vaHA (seqPrefix h B) n = true) ∧
  ∀ (n : ℕ) (x : ℕ → Bool), apBT (deTE (h (2 * n))).2
   (boolPrefix x (deTE (h (2 * n))).1) = boolPrefix (φ x) n := by
 rcases enCMG φ φ.continuous with ⟨cPhi₀, hcPhi₀⟩
 rcases enCMG φ.symm φ.symm.continuous with ⟨cPsi₀, hcPsi₀⟩
 let cPhi := cPhi₀
 let cPsi := cPsi₀
 have hPhi := hcPhi₀
 have hPsi := hcPsi₀
 let h : ℕ → ℕ := fun k => if k % 2 = 0 then cPhi (k / 2) else cPsi (k / 2)
 have heven : ∀ n, h (2 * n) = cPhi n := fun n => by simp [h]
 have hodd : ∀ n, h (2 * n + 1) = cPsi n := fun n => by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [h, hm, hd]
 refine ⟨h, fun n => ?_, fun n x => by rw [heven]; exact (hPhi n).2.2 x⟩
 let mPhi0 := (cPhi n).unpair.1
 let mPsi0 := (cPsi n).unpair.1
 let B := max (2 * (n + 1) + 2) (max (2 * mPsi0 + 1) (2 * mPhi0 + 2))
 refine ⟨B, ?_⟩
 have hget : ∀ i < B, ((seqPrefix h B)[i]?).getD 0 = h i := fun i hi => by rw [sePGE? h hi]; rfl
 have hb1 : 2 * (n + 1) + 2 ≤ B := le_max_left _ _
 have hb2 : 2 * mPsi0 < B := by
  have : 2 * mPsi0 + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _); omega
 have hb3 : 2 * mPhi0 + 1 < B := by
  have : 2 * mPhi0 + 2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _); omega
 unfold vaHA
 simp only [sePL, hget (2 * n) (by omega), hget (2 * n + 1) (by omega),
  hget (2 * (n + 1)) (by omega), hget (2 * (n + 1) + 1) (by omega), heven, hodd]
 have hnlt : Nat.blt B B = false := by
  cases hc : Nat.blt B B; · rfl
  exact absurd ((naBET1 B B).mp hc) (lt_irrefl B)
 change (if Nat.blt B B = true then false else _) = true
 rw [if_neg (by rw [hnlt]; exact Bool.false_ne_true)]
 simp only [Bool.and_eq_true]
 refine ⟨⟨⟨(hPhi n).2.1, (hPsi n).2.1⟩, ?_⟩, ?_⟩
 · rw [hget (2 * mPsi0) hb2, heven]
   exact vaIBO n φ.symm φ cPsi cPhi φ.left_inv (hPsi n).1
    (fun k => ⟨(hPhi k).1, (hPhi k).2.2⟩) (hPsi n).2.2
 · rw [hget (2 * mPhi0 + 1) hb3, hodd]
   exact vaIBO n φ φ.symm cPhi cPsi φ.right_inv (hPhi n).1
    (fun k => ⟨(hPsi k).1, (hPsi k).2.2⟩) (hPhi n).2.2
private def inCA (flip : Bool) (p : ℕ) (pref : List ℕ) (a b : ℕ) : Bool :=
 if Nat.beq a.unpair.1 0 then vaHA pref a.unpair.2
 else
  let u : List Bool := (Encodable.decode (α := List Bool) a.unpair.2.unpair.1).getD []
  let n := a.unpair.2.unpair.2
  let K := b.unpair.1
  let M := b.unpair.2
  let xPref : List Bool → ℕ → List Bool := fun w L => (List.range L).map (paBL w)
  if !flip then
   let cN := (pref[2 * (n + 1)]?).getD 0
   let cM := (pref[2 * M]?).getD 0
   if Nat.blt pref.length (max (2 * (n + 1) + 1) (2 * M + 1)) then false
   else
    let (mN, tN) := deTE cN
    let (mM, tM) := deTE cM
    match emPB K (xPref u K) p.unpair.1 mN with
    | some v₁ =>
     let lhs := (apBT tN v₁)[n]?
     let phiX := apBT tM (xPref u mM)
     (lhs.isSome) && (lhs == emNB M phiX p.unpair.2 n)
    | none => false
  else
   let cN := (pref[2 * (n + 1)]?).getD 0
   let cM := (pref[2 * M]?).getD 0
   if Nat.blt pref.length (max (2 * (n + 1) + 1) (2 * M + 1)) then false
   else
    let (mN, tN) := deTE cN
    let (mM, tM) := deTE cM
    match emPB K (xPref u K) p.unpair.1 mM with
    | some v₁ =>
     let phiF1 := apBT tM v₁
     let rhs := (apBT tN (xPref u mN))[n]?
     (rhs.isSome) && (emNB M phiF1 p.unpair.2 n == rhs)
    | none => false
private lemma prBBEq : Primrec₂ (fun a b : Bool => a == b) :=
 Primrec.to₂ ((Primrec.cond Primrec.snd Primrec.fst (Primrec.not.comp Primrec.fst)).of_eq
  (g := fun p : Bool × Bool => p.1 == p.2) fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
private lemma prISD1 : Primrec (fun p : Option Bool × Option Bool => p.2.isSome && (p.1 == p.2)) :=
 (Primrec.option_casesOn Primrec.snd (Primrec.const false)
  (Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const false)
   (prBBEq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).of_eq
  fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
private def d1Body (v : Option (List Bool)) (tM : List (List Bool))
  (rhs : Option Bool) (M e2 n : ℕ) : Bool :=
 match v with
 | some v₁ => rhs.isSome && (emNB M (apBT tM v₁) e2 n == rhs)
 | none => false
private lemma prD1B :
  Primrec (fun q : (Option (List Bool) × List (List Bool)) × (Option Bool × (ℕ × (ℕ × ℕ))) =>
   d1Body q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
 let Q := (Option (List Bool) × List (List Bool)) × (Option Bool × (ℕ × (ℕ × ℕ)))
 have hq1 : Primrec (fun r : Q × List Bool => r.1) := Primrec.fst
 have hM := (Primrec.fst.comp Primrec.snd).comp (Primrec.snd.comp hq1)
 have he2 := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.snd.comp hq1)
 have hn := (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.snd.comp hq1)
 have htM := (Primrec.snd.comp Primrec.fst).comp hq1
 have hrhs := (Primrec.fst.comp Primrec.snd).comp hq1
 have hphi := prABT.comp htM Primrec.snd
 have hlhs := prENB.comp (Primrec.pair (Primrec.pair hM hphi) (Primrec.pair he2 hn))
 exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const false)
  (prISD1.comp (Primrec.pair hlhs hrhs)).to₂).of_eq fun q => by cases q.1.1 <;> rfl
private lemma prICA (flip : Bool) :
 Primrec (fun q : (ℕ × List ℕ) × (ℕ × ℕ) =>
  inCA flip q.1.1 q.1.2 q.2.1 q.2.2) := by
 let T := (ℕ × List ℕ) × (ℕ × ℕ)
 have hp : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
 have hpr : Primrec (fun q : T => q.1.2) := Primrec.snd.comp Primrec.fst
 have ha : Primrec (fun q : T => q.2.1) := Primrec.fst.comp Primrec.snd
 have hb : Primrec (fun q : T => q.2.2) := Primrec.snd.comp Primrec.snd
 have ha1 := (Primrec.fst.comp Primrec.unpair).comp ha
 have ha2 := (Primrec.snd.comp Primrec.unpair).comp ha
 have hu : Primrec (fun q : T =>
  (Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD []) :=
  Primrec.option_getD.comp (Primrec.decode.comp ((Primrec.fst.comp Primrec.unpair).comp ha2))
   (Primrec.const [])
 have hn := (Primrec.snd.comp Primrec.unpair).comp ha2
 have hK := (Primrec.fst.comp Primrec.unpair).comp hb
 have hM := (Primrec.snd.comp Primrec.unpair).comp hb
 have hxP : ∀ {fL : T → ℕ}, Primrec fL → Primrec (fun q : T => (List.range (fL q)).map (paBL
   ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD []))) := fun hfL =>
  Primrec.list_map (Primrec.list_range.comp hfL)
   (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hu.comp Primrec.fst) Primrec.snd)
    (Primrec.const false)).to₂
 have hcN := Primrec.option_getD.comp
  (Primrec.list_getElem?.comp hpr (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hn)))
  (Primrec.const 0)
 have hcM := Primrec.option_getD.comp
  (Primrec.list_getElem?.comp hpr (Primrec.nat_mul.comp (Primrec.const 2) hM))
  (Primrec.const 0)
 have hbnd := Primrec.nat_max.comp
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hn)))
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hM))
 have hdN := prDTE.comp hcN
 have hdM := prDTE.comp hcM
 have hmN := Primrec.fst.comp hdN
 have htN := Primrec.snd.comp hdN
 have hmM := Primrec.fst.comp hdM
 have htM := Primrec.snd.comp hdM
 have he1 := (Primrec.fst.comp Primrec.unpair).comp hp
 have he2 := (Primrec.snd.comp Primrec.unpair).comp hp
 have hdir0 : Primrec (fun q : T =>
  match emPB q.2.2.unpair.1 ((List.range q.2.2.unpair.1).map (paBL
    ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD [])))
   q.1.1.unpair.1 (deTE ((q.1.2[2 * (q.2.1.unpair.2.unpair.2 + 1)]?).getD 0)).1
  with
  | some v₁ =>
   let tN := (deTE ((q.1.2[2 * (q.2.1.unpair.2.unpair.2 + 1)]?).getD 0)).2
   let lhs := (apBT tN v₁)[q.2.1.unpair.2.unpair.2]?
   let phiX := apBT (deTE ((q.1.2[2 * q.2.2.unpair.2]?).getD 0)).2
    ((List.range (deTE ((q.1.2[2 * q.2.2.unpair.2]?).getD 0)).1).map
     (paBL ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD [])))
   lhs.isSome && (lhs == emNB q.2.2.unpair.2 phiX q.1.1.unpair.2 q.2.1.unpair.2.unpair.2)
  | none => false) := by
  have hep := prEPB.comp (Primrec.pair (Primrec.pair hK (hxP hK)) (Primrec.pair he1 hmN))
  have hlhs := Primrec.list_getElem?.comp
   (prABT.comp (htN.comp Primrec.fst) Primrec.snd) (hn.comp Primrec.fst)
  have hphiX : Primrec (fun q : T =>
    apBT (deTE ((q.1.2[2 * q.2.2.unpair.2]?).getD 0)).2 ((List.range (deTE ((q.1.2[2 *
      q.2.2.unpair.2]?).getD 0)).1).map (paBL ((Encodable.decode (α :=
        List Bool) q.2.1.unpair.2.unpair.1).getD [])))) := prABT.comp htM (hxP hmM)
  have hrhs : Primrec (fun s : T × List Bool =>
    emNB s.1.2.2.unpair.2 (apBT (deTE ((s.1.1.2[2 * s.1.2.2.unpair.2]?).getD 0)).2 ((List.range
      (deTE ((s.1.1.2[2 * s.1.2.2.unpair.2]?).getD 0)).1).map (paBL ((Encodable.decode (α :=
        List Bool) s.1.2.1.unpair.2.unpair.1).getD [])))) s.1.1.1.unpair.2
          s.1.2.1.unpair.2.unpair.2) := prENB.comp
   (Primrec.pair (Primrec.pair (hM.comp Primrec.fst) (hphiX.comp Primrec.fst))
    (Primrec.pair (he2.comp Primrec.fst) (hn.comp Primrec.fst)))
  have hbeqOpt : Primrec₂ (fun x y : Option Bool => x == y) := by
   have h1 : Primrec (fun p : Option Bool × Option Bool => p.1 == p.2) :=
    (Primrec.option_casesOn (Primrec.fst (α := Option Bool) (β := Option Bool))
     (Primrec.option_casesOn Primrec.snd (Primrec.const true) (Primrec.const false).to₂)
     (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const false)
      (Primrec.cond (Primrec.snd.comp Primrec.fst) Primrec.snd
       (Primrec.not.comp Primrec.snd)).to₂).to₂).of_eq
     fun ⟨x, y⟩ => by
      cases x with
      | none => cases y <;> rfl
      | some a => cases y with | none => rfl | some b => cases a <;> cases b <;> rfl
   exact h1.to₂
  exact (Primrec.option_casesOn hep (Primrec.const false)
   (Primrec.and.comp (Primrec.option_isSome.comp hlhs) (hbeqOpt.comp hlhs hrhs)).to₂).of_eq
   fun q => by
    dsimp only
    cases emPB q.2.2.unpair.1 ((List.range q.2.2.unpair.1).map (paBL
      ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD [])))
     q.1.1.unpair.1
     (deTE ((q.1.2[2 * (q.2.1.unpair.2.unpair.2 + 1)]?).getD 0)).1 <;> rfl
 have hdir1 : Primrec (fun q : T =>
  match emPB q.2.2.unpair.1 ((List.range q.2.2.unpair.1).map (paBL
    ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD [])))
   q.1.1.unpair.1 (deTE ((q.1.2[2 * q.2.2.unpair.2]?).getD 0)).1
  with
  | some v₁ =>
   let phiF1 := apBT (deTE ((q.1.2[2 * q.2.2.unpair.2]?).getD 0)).2 v₁
   let dN := deTE ((q.1.2[2 * (q.2.1.unpair.2.unpair.2 + 1)]?).getD 0)
   let xN := (List.range dN.1).map (paBL
    ((Encodable.decode (α := List Bool) q.2.1.unpair.2.unpair.1).getD []))
   let rhs := (apBT dN.2 xN)[q.2.1.unpair.2.unpair.2]?
   rhs.isSome && (emNB q.2.2.unpair.2 phiF1 q.1.1.unpair.2 q.2.1.unpair.2.unpair.2 == rhs)
  | none => false) := by
  have hep := prEPB.comp (Primrec.pair (Primrec.pair hK (hxP hK)) (Primrec.pair he1 hmM))
  have hrhs := Primrec.list_getElem?.comp (prABT.comp htN (hxP hmN)) hn
  exact (prD1B.comp (Primrec.pair (Primrec.pair hep htM)
   (Primrec.pair hrhs (Primrec.pair hM (Primrec.pair he2 hn))))).of_eq fun _ => rfl
 cases flip
 · exact (prI (prNB.comp ha1 (Primrec.const 0)) (prVHA.comp hpr ha2)
    (prI (prNB1.comp (Primrec.list_length.comp hpr) hbnd)
     (Primrec.const false) hdir0)).of_eq fun _ => rfl
 · exact (prI (prNB.comp ha1 (Primrec.const 0)) (prVHA.comp hpr ha2)
    (prI (prNB1.comp (Primrec.list_length.comp hpr) hbnd)
     (Primrec.const false) hdir1)).of_eq fun _ => rfl
private lemma isS1E1 (flip : Bool) :
 IsSigma11 (fun p : ℕ =>
  ∃ f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool), DefinesCantorHomeo (decodeOracle p.unpair.1) f₁ ∧
   DefinesCantorHomeo (decodeOracle p.unpair.2) f₂ ∧
   if !flip then AreTopologicallyConjugate f₁ f₂
   else AreTopologicallyConjugate f₁ f₂.symm) := by
 have hH : IsSigma11 EffectiveCantorHomeo := isS1O1 effectiveCantorHomeo_pi02_complete.2.2.2.1
 have hpull : ∀ (sel : ℕ → ℕ), Primrec sel →
  IsSigma11 (fun p => EffectiveCantorHomeo (sel p)) := fun sel hsel => by
  rcases hH with ⟨R, hR, hRH⟩
  rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
  exact ⟨fun q => b (sel q.1, q.2) = true, coPIB.mpr ⟨_, hb.comp (Computable.pair
    (hsel.to_comp.comp Computable.fst) Computable.snd), fun _ => Iff.rfl⟩,
   fun p => by simp only [hRH (sel p), hbiff]⟩
 let C : ℕ → Prop := fun p => ∃ h : ℕ → ℕ, ∀ a : ℕ, ∃ b : ℕ, inCA flip p (seqPrefix h b) a b = true
 have hC : IsSigma11 C := isS1O3 (prICA flip).to_comp fun _ => Iff.rfl
 have hall := isS1A (isS1A (hpull _ (Primrec.fst.comp Primrec.unpair))
   (hpull _ (Primrec.snd.comp Primrec.unpair))) hC
 rcases hall with ⟨R, hR, hRiff⟩
 have hrange_bp : ∀ (x : ℕ → Bool) (L : ℕ),
  ((List.range L).map x) = boolPrefix x L := fun x L => by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.range_succ, boolPrefix, ih]
 refine ⟨R, hR, fun p => ?_⟩
 rw [← hRiff p]; constructor
 · rintro ⟨f₁, f₂, hf₁, hf₂, hconj⟩
   have hconj' : ∃ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool), ∀ x,
    if !flip then φ (f₁ x) = f₂ (φ x) else f₂ (φ (f₁ x)) = φ x := by
    cases flip
    · rcases hconj with ⟨φ, hφ⟩; exact ⟨φ, hφ⟩
    · rcases hconj with ⟨φ, hφ⟩
      exact ⟨φ, fun x => by simpa using congrArg f₂ (hφ x)⟩
   rcases hconj' with ⟨φ, hφ⟩
   rcases exHC φ with ⟨h, hval, htab⟩
   refine ⟨⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, ⟨h, fun a => ?_⟩⟩
   cases ha0 : Nat.beq a.unpair.1 0
   · let u : List Bool := (Encodable.decode (α := List Bool) a.unpair.2.unpair.1).getD []
     let n := a.unpair.2.unpair.2
     let x := paBL u
     cases flip
     · rcases emNBC (n := n) hf₂ (x := φ x) with ⟨M₀, hM₀⟩
       let M := max M₀ (n + 1)
       let mN := (deTE (h (2 * (n + 1)))).1
       rcases emPBC hf₁ mN (x := x) with ⟨K₀, hK₀⟩
       let bnd := max (2 * (n + 1) + 1) (2 * M + 1)
       let K := max K₀ bnd
       let b := Nat.pair K M
       have hbnb : bnd ≤ b := le_trans (le_max_right K₀ bnd) (Nat.left_le_pair K M)
       have hnlt : Nat.blt b bnd = false := by
        cases hc : Nat.blt b bnd; · rfl
        have := (naBET1 _ _).mp hc; omega
       have hg1 : ((seqPrefix h b)[2 * (n + 1)]?).getD 0 = h (2 * (n + 1)) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hbnb))]; rfl
       have hg2 : ((seqPrefix h b)[2 * M]?).getD 0 = h (2 * M) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hbnb))]; rfl
       refine ⟨b, ?_⟩
       unfold inCA
       simp only [ha0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, sePL, hrange_bp]
       have h2n1 : 2 * (n + 1) < b := by omega
       have h2M : 2 * M < b := by omega
       dsimp only [b, mN, x, u, n, bnd] at hK₀ hM₀ hnlt h2n1 h2M ⊢
       simp only [Nat.unpair_pair, sePGE? h h2n1, sePGE? h h2M, Option.getD_some, hnlt,
        Bool.false_eq_true, ↓reduceIte]
       rw [hK₀ K (le_max_left _ _)]; dsimp only
       rw [htab (n + 1) (f₁ x), boPGE? (φ (f₁ x)) (Nat.lt_succ_self n), htab M x,
        hM₀ M (le_max_left _ _), hφ x]
       simp; rfl
     · rcases emNBC (n := n) hf₂ (x := φ (f₁ x)) with ⟨M₀, hM₀⟩
       let M := max M₀ (n + 1)
       let mM := (deTE (h (2 * M))).1
       rcases emPBC hf₁ mM (x := x) with ⟨K₀, hK₀⟩
       let bnd := max (2 * (n + 1) + 1) (2 * M + 1)
       let K := max K₀ bnd
       let b := Nat.pair K M
       have hbnb : bnd ≤ b := le_trans (le_max_right K₀ bnd) (Nat.left_le_pair K M)
       have hnlt : Nat.blt b bnd = false := by
        cases hc : Nat.blt b bnd; · rfl
        have := (naBET1 _ _).mp hc; omega
       have hg1 : ((seqPrefix h b)[2 * (n + 1)]?).getD 0 = h (2 * (n + 1)) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hbnb))]; rfl
       have hg2 : ((seqPrefix h b)[2 * M]?).getD 0 = h (2 * M) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hbnb))]; rfl
       refine ⟨b, ?_⟩
       unfold inCA; simp only [ha0, Bool.false_eq_true, ↓reduceIte, Bool.not_true, sePL, hrange_bp]
       have h2n1 : 2 * (n + 1) < b := by omega
       have h2M : 2 * M < b := by omega
       dsimp only [b, mM, x, u, n, bnd] at hK₀ hM₀ hnlt h2n1 h2M ⊢
       simp only [Nat.unpair_pair, sePGE? h h2n1, sePGE? h h2M, Option.getD_some, hnlt,
        Bool.false_eq_true, ↓reduceIte]
       rw [hK₀ K (le_max_left _ _)]; dsimp only
       rw [htab M (f₁ x), htab (n + 1) x, boPGE? (φ x) (Nat.lt_succ_self n),
        hM₀ M (le_max_left _ _), hφ x]
       simp; rfl
   · rcases hval a.unpair.2 with ⟨B, hB⟩
     exact ⟨B, by simp [inCA, ha0, hB]⟩
 · rintro ⟨⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩, ⟨h, hall⟩⟩
   have hval : ∀ n, ∃ B, vaHA (seqPrefix h B) n = true := fun n => by
    rcases hall (Nat.pair 0 n) with ⟨B, hB⟩
    exact ⟨B, by simpa [inCA] using hB⟩
   rcases enDHI h hval with ⟨φ, htab⟩
   refine ⟨f₁, f₂, hf₁, hf₂, ?_⟩
   cases flip
   · refine ⟨φ, fun x => ?_⟩
     refine congrFun (paBLD (φ.continuous.comp f₁.continuous)
      (f₂.continuous.comp φ.continuous) fun u => funext fun n => ?_) x
     rcases hall (Nat.pair 1 (Nat.pair (Encodable.encode u) n)) with ⟨b, hb⟩
     unfold inCA at hb
     simp only [Nat.unpair_pair, Nat.beq, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Encodable.encodek, Option.getD_some, sePL, hrange_bp] at hb
     set bnd := max (2 * (n + 1) + 1) (2 * b.unpair.2 + 1)
     cases hlt : Nat.blt b bnd
     · have hle : bnd ≤ b := by by_contra hn; rw [(naBET1 _ _).mpr (by omega)] at hlt; cases hlt
       have hg1 : ((seqPrefix h b)[2 * (n + 1)]?).getD 0 = h (2 * (n + 1)) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hle))]; rfl
       have hg2 : ((seqPrefix h b)[2 * b.unpair.2]?).getD 0 = h (2 * b.unpair.2) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hle))]; rfl
       simp only [hlt, Bool.false_eq_true, ↓reduceIte, hg1, hg2] at hb
       cases hep : emPB b.unpair.1 (boolPrefix (paBL u) b.unpair.1) p.unpair.1
        (deTE (h (2 * (n + 1)))).1 with
       | none => simp [hep] at hb
       | some v₁ =>
        simp only [hep, emPBS hf₁ hep, htab (n + 1) (f₁ (paBL u)),
         boPGE? _ (Nat.lt_succ_self n), Option.isSome_some, Bool.true_and,
         htab b.unpair.2 (paBL u), beq_iff_eq] at hb
        rcases emNBS hb.symm with ⟨t, _, hnt, hemt⟩
        rcases hf₂ (φ (paBL u)) n with ⟨t', hnt', hemt'⟩
        exact orEAU (isNEU hnt hnt' ▸ hemt) hemt'
     · simp [hlt] at hb
   · refine ⟨φ, fun x => f₂.injective ?_⟩
     rw [Homeomorph.apply_symm_apply]
     refine congrFun (paBLD (f₂.continuous.comp (φ.continuous.comp f₁.continuous))
      φ.continuous fun u => funext fun n => ?_) x
     rcases hall (Nat.pair 1 (Nat.pair (Encodable.encode u) n)) with ⟨b, hb⟩
     unfold inCA at hb
     simp only [Nat.unpair_pair, Nat.beq, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      Encodable.encodek, Option.getD_some, sePL, hrange_bp] at hb
     set bnd := max (2 * (n + 1) + 1) (2 * b.unpair.2 + 1)
     cases hlt : Nat.blt b bnd
     · have hle : bnd ≤ b := by by_contra hn; rw [(naBET1 _ _).mpr (by omega)] at hlt; cases hlt
       have hg1 : ((seqPrefix h b)[2 * (n + 1)]?).getD 0 = h (2 * (n + 1)) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) hle))]; rfl
       have hg2 : ((seqPrefix h b)[2 * b.unpair.2]?).getD 0 = h (2 * b.unpair.2) := by
        rw [sePGE? h (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hle))]; rfl
       simp only [hlt, Bool.false_eq_true, ↓reduceIte, hg1, hg2] at hb
       cases hep : emPB b.unpair.1 (boolPrefix (paBL u) b.unpair.1) p.unpair.1
        (deTE (h (2 * b.unpair.2))).1 with
       | none => simp [hep] at hb
       | some v₁ =>
        simp only [hep, emPBS hf₁ hep, htab b.unpair.2 (f₁ (paBL u)),
         htab (n + 1) (paBL u), boPGE? _ (Nat.lt_succ_self n),
         Option.isSome_some, Bool.true_and, beq_iff_eq] at hb
        rcases emNBS hb with ⟨t, _, hnt, hemt⟩
        rcases hf₂ (φ (f₁ (paBL u))) n with ⟨t', hnt', hemt'⟩
        exact (orEAU (isNEU hnt hnt' ▸ hemt) hemt').symm
     · simp [hlt] at hb

/-- The effective Cantor isomorphism index set `EffectiveCantorIso` belongs to the lightface
analytical class `Sigma^1_1`, and so does the flip-conjugacy index set `EffectiveCantorFlipIso`. -/
theorem isSigma11_effectiveCantorIso_and_flip :
    IsSigma11 EffectiveCantorIso ∧ IsSigma11 EffectiveCantorFlipIso := by
 have h0 : IsSigma11 EffectiveCantorIso := by
  rcases isS1E1 false with ⟨R, hR, hiff⟩
  refine ⟨R, hR, fun p => Iff.trans ?_ (hiff p)⟩
  simp only [EffectiveCantorIso, AreTopologicallyConjugate, Bool.not_false]; rfl
 have h1 := isS1E1 true
 rcases isS1O2 h0 h1 with ⟨R, hR, hiff⟩
 refine ⟨h0, ⟨R, hR, fun p => ?_⟩⟩
 rw [← hiff p]
 simp only [EffectiveCantorFlipIso, EffectiveCantorIso, AreFlipConjugate, Bool.not_true,
  Bool.false_eq_true, ↓reduceIte]
 constructor
 · rintro ⟨f₁, f₂, hf₁, hf₂, hc | hc⟩
   · exact Or.inl ⟨f₁, f₂, hf₁, hf₂, hc⟩
   · exact Or.inr ⟨f₁, f₂, hf₁, hf₂, hc⟩
 · rintro (⟨f₁, f₂, hf₁, hf₂, hc⟩ | ⟨f₁, f₂, hf₁, hf₂, hc⟩)
   · exact ⟨f₁, f₂, hf₁, hf₂, Or.inl hc⟩
   · exact ⟨f₁, f₂, hf₁, hf₂, Or.inr hc⟩

/-- A Boolean predicate `S : List Nat -> Bool` defines a rooted tree on `Nat` if it contains the
root `[]` and is closed under dropping the last coordinate. -/
def IsRootedTree (S : List ℕ → Bool) : Prop :=
  S [] = true ∧ ∀ (u : List ℕ) (a : ℕ), S (u ++ [a]) = true → S u = true

/-- A rooted tree `S` is an even-child tree if every child label is even (leaving infinitely many
unused odd labels at every node). -/
def IsEvenChildTree (S : List ℕ → Bool) : Prop :=
  IsRootedTree S ∧ ∀ (u : List ℕ) (a : ℕ), S (u ++ [a]) = true → a % 2 = 0

/-- Two rooted trees `S_1, S_2` on `Nat` are isomorphic if there is a root- and prefix-preserving
bijection between their node sets. -/
def RootedTreesIso (S₁ S₂ : List ℕ → Bool) : Prop :=
  ∃ ψ : List ℕ → List ℕ,
    ψ [] = [] ∧
      Set.BijOn ψ {u | S₁ u = true} {v | S₂ v = true} ∧
      ∀ u, S₁ u = true → ∀ v, S₁ v = true → (u <+: v ↔ ψ u <+: ψ v)

/-- Prefix-free even-run unary encoding `w(sigma) = 0^{2 a_0} 1 ... 0^{2 a_{m-1}} 1` of `sigma :
List Nat`. -/
def treeCodeWord : List ℕ → List Bool
  | [] => []
  | a :: rest => List.replicate (2 * a) false ++ (true :: treeCodeWord rest)

/-- Prefix of the clopen heteroclinic transit cylinder `H_{tau, j} = [w(tau) 0^{2j + 1} 1]`. -/
def transitPrefix (τ : List ℕ) (j : ℕ) : List Bool :=
  treeCodeWord τ ++ List.replicate (2 * j + 1) false ++ [true]

/-- Prepend a finite bit word `w` to an infinite bit stream `z : Nat -> Bool`. -/
def prependBits (w : List Bool) (z : ℕ → Bool) (i : ℕ) : Bool :=
  match w[i]? with
  | Option.some b => b
  | Option.none => z (i - w.length)

/-- Canonical fixed point `p_sigma = w(sigma) 0^infty in {0, 1}^Nat` encoding a finite sequence
`sigma : List Nat`. -/
def treeVertexPoint (σ : List ℕ) : ℕ → Bool :=
  prependBits (treeCodeWord σ) (fun _ => false)

/-- One-pass finite-prefix scanner detecting the first odd zero-run transit block `H_{tau, j}` and
returning `((tau, j), |transitPrefix tau j|)`. -/
def parseTransitAux : List Bool → List ℕ → ℕ → ℕ → Option ((List ℕ × ℕ) × ℕ)
  | [], _, _, _ => Option.none
  | false :: bs, acc, run, pos => parseTransitAux bs acc (run + 1) (pos + 1)
  | true :: bs, acc, run, pos =>
      if Nat.beq (run % 2) 0 then parseTransitAux bs (acc ++ [run / 2]) 0 (pos + 1)
      else Option.some ((acc, run / 2), pos + 1)

/-- Forward step on transit-cylinder indices `(tau, j)` linking each active child edge `sigma ++
[a] in S` along a doubly infinite heteroclinic chain from `p_{sigma ++ [a]}` to `p_sigma`. -/
def transitStepFwd (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) : List ℕ × ℕ :=
  if Nat.beq (j % 2) 1 then
    match τ.reverse with
    | [] => (τ, j)
    | a :: revSig =>
        if S τ then
          match j / 2 with
          | 0 => (revSig.reverse, 2 * Nat.pair a 0)
          | m + 1 => (τ, 2 * m + 1)
        else (τ, j)
  else
    let p := j / 2
    if S (τ ++ [p.unpair.1]) then (τ, 2 * Nat.pair p.unpair.1 (p.unpair.2 + 1)) else (τ, j)

/-- Backward step on transit-cylinder indices `(tau, j)`, inverse to `transitStepFwd S`. -/
def transitStepBwd (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) : List ℕ × ℕ :=
  if Nat.beq (j % 2) 1 then
    match τ.reverse with
    | [] => (τ, j)
    | _ :: _ => if S τ then (τ, 2 * (j / 2 + 1) + 1) else (τ, j)
  else
    let p := j / 2
    if S (τ ++ [p.unpair.1]) then
      match p.unpair.2 with
      | 0 => (τ ++ [p.unpair.1], 1)
      | idx + 1 => (τ, 2 * Nat.pair p.unpair.1 idx)
    else (τ, j)

/-- Underlying forward map of the heteroclinic Cantor homeomorphism `f_S : {0, 1}^Nat -> {0,
1}^Nat`, computed with uniform finite lookahead `k + 5`. -/
def treeHomeoMap (S : List ℕ → Bool) (x : ℕ → Bool) (k : ℕ) : Bool :=
  match parseTransitAux (boolPrefix x (k + 5)) [] 0 0 with
  | Option.none => x k
  | Option.some ((τ, j), off) =>
      let nxt := transitStepFwd S τ j
      prependBits (transitPrefix nxt.1 nxt.2) (fun i => x (off + i)) k

/-- Underlying inverse map `f_S^{-1} : {0, 1}^Nat -> {0, 1}^Nat` with uniform polynomial
lookahead. -/
def treeHomeoInvMap (S : List ℕ → Bool) (x : ℕ → Bool) (k : ℕ) : Bool :=
  match parseTransitAux (boolPrefix x (4 * (k + 2) * (k + 2) + 6)) [] 0 0 with
  | Option.none => x k
  | Option.some ((τ, j), off) =>
      let prv := transitStepBwd S τ j
      prependBits (transitPrefix prv.1 prv.2) (fun i => x (off + i)) k

/-- Heteroclinic directed relation `p ~>_f q` between distinct points of Cantor space: there exists
an orbit converging to `p` as `t -> -infty` and to `q` as `t -> +infty`. -/
def HasHeteroclinicOrbit (f : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (p q : ℕ → Bool) : Prop :=
  p ≠ q ∧ ∃ x : ℕ → Bool,
    Filter.Tendsto (fun n : ℕ => (f.symm^[n]) x) Filter.atTop (nhds p) ∧
      Filter.Tendsto (fun n : ℕ => (f^[n]) x) Filter.atTop (nhds q)

/-- A point `x` is non-wandering for a homeomorphism `f` if every open neighborhood of `x` returns
to meet itself under some positive iterate `f^[n]` (`n >= 1`). -/
def IsNonWanderingPt (f : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (x : ℕ → Bool) : Prop :=
  ∀ U : Set (ℕ → Bool), IsOpen U → x ∈ U → ∃ n : ℕ, 1 ≤ n ∧ (U ∩ f^[n] ⁻¹' U).Nonempty

/-- Length-`N` resolution-`r` forward orbit trace of `x` under `f`, recording the length-`r`
clopen-cylinder name of `f^[t] x` for `0 <= t < N`. -/
def orbitTrace (f : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (r N : ℕ) (x : ℕ → Bool) : List (List Bool) :=
  (List.range N).map fun t => boolPrefix (f^[t] x) r

private lemma prBA (u v : List Bool) (z : ℕ → Bool) :
 prependBits (u ++ v) z = prependBits u (prependBits v z) := by
 funext i
 by_cases hiu : i < u.length
 · simp [prependBits, List.getElem?_append_left hiu, List.getElem?_eq_getElem hiu]
 · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
   simp only [prependBits, List.getElem?_append_right hge, List.getElem?_eq_none hge,
    List.length_append]
   by_cases hiv : i - u.length < v.length
   · simp [List.getElem?_eq_getElem hiv]
   · simp [List.getElem?_eq_none (Nat.le_of_not_lt hiv)]; congr 1; omega
private lemma prBRI {c₁ c₂ : ℕ} {y₁ y₂ : ℕ → Bool}
 (h : prependBits (List.replicate c₁ false ++ [true]) y₁ =
  prependBits (List.replicate c₂ false ++ [true]) y₂) : c₁ = c₂ ∧ y₁ = y₂ := by
 have hc : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · have := congrFun h c₁
    simp [prependBits, List.getElem?_append, hlt] at this
  · exact heq
  · have := congrFun h c₂
    simp [prependBits, List.getElem?_append, hgt] at this
 subst hc
 refine ⟨rfl, funext fun i => ?_⟩
 have := congrFun h (c₁ + 1 + i)
 have hlen : (List.replicate c₁ false ++ [true]).length = c₁ + 1 := by simp
 have hge : (List.replicate c₁ false ++ [true]).length ≤ c₁ + 1 + i := by omega
 simpa [prependBits, List.getElem?_eq_none hge, hlen] using this
private lemma trCWA (u v : List ℕ) :
 treeCodeWord (u ++ v) = treeCodeWord u ++ treeCodeWord v := by
 induction u with
 | nil => rfl
 | cons a u ih => simp [treeCodeWord, ih, List.append_assoc]
private lemma trVPI : Function.Injective treeVertexPoint := by
 intro u v h
 induction u generalizing v with
 | nil =>
  cases v with
  | nil => rfl
  | cons b v =>
   have := congrFun h (2 * b)
   simp [treeVertexPoint, treeCodeWord, prependBits] at this
 | cons a u ih =>
  cases v with
  | nil =>
   have := congrFun h (2 * a)
   simp [treeVertexPoint, treeCodeWord, prependBits] at this
  | cons b v =>
   have h' : prependBits (List.replicate (2 * a) false ++ [true]) (treeVertexPoint u) =
    prependBits (List.replicate (2 * b) false ++ [true]) (treeVertexPoint v) := by
    simpa [treeVertexPoint, treeCodeWord, ← prBA, List.append_assoc] using h
   rcases prBRI h' with ⟨hab, huv⟩
   exact congrArg₂ List.cons (by omega) (ih huv)
private lemma trPI {τ₁ τ₂ : List ℕ} {j₁ j₂ : ℕ} {z₁ z₂ : ℕ → Bool}
 (h : prependBits (transitPrefix τ₁ j₁) z₁ = prependBits (transitPrefix τ₂ j₂) z₂) :
 τ₁ = τ₂ ∧ j₁ = j₂ ∧ z₁ = z₂ := by
 induction τ₁ generalizing τ₂ with
 | nil =>
  cases τ₂ with
  | nil =>
   simp only [transitPrefix, treeCodeWord, List.nil_append] at h
   rcases prBRI h with ⟨hj, hz⟩
   exact ⟨rfl, by omega, hz⟩
  | cons b τ₂ =>
   have h' : prependBits (List.replicate (2 * j₁ + 1) false ++ [true]) z₁ =
    prependBits (List.replicate (2 * b) false ++ [true])
     (prependBits (transitPrefix τ₂ j₂) z₂) := by
    simpa [transitPrefix, treeCodeWord, ← prBA, List.append_assoc] using h
   have := (prBRI h').1; omega
 | cons a τ₁ ih =>
  cases τ₂ with
  | nil =>
   have h' : prependBits (List.replicate (2 * a) false ++ [true])
    (prependBits (transitPrefix τ₁ j₁) z₁) =
    prependBits (List.replicate (2 * j₂ + 1) false ++ [true]) z₂ := by
    simpa [transitPrefix, treeCodeWord, ← prBA, List.append_assoc] using h
   have := (prBRI h').1; omega
  | cons b τ₂ =>
   have h' : prependBits (List.replicate (2 * a) false ++ [true])
    (prependBits (transitPrefix τ₁ j₁) z₁) =
    prependBits (List.replicate (2 * b) false ++ [true])
     (prependBits (transitPrefix τ₂ j₂) z₂) := by
    simpa [transitPrefix, treeCodeWord, ← prBA, List.append_assoc] using h
   rcases prBRI h' with ⟨hab, hrest⟩
   rcases ih hrest with ⟨hτ, hj, hz⟩
   exact ⟨congrArg₂ List.cons (by omega) hτ, hj, hz⟩
private lemma paTAR (r : ℕ) (bs : List Bool) (acc : List ℕ) (run pos : ℕ) :
 parseTransitAux (List.replicate r false ++ bs) acc run pos =
  parseTransitAux bs acc (run + r) (pos + r) := by
 induction r generalizing run pos with
 | zero => simp
 | succ r ih =>
  simp only [List.replicate_succ, List.cons_append, parseTransitAux, ih]
  congr 1 <;> omega
private lemma paTAT (τ : List ℕ) (j : ℕ) (rest : List Bool) (acc : List ℕ) (pos : ℕ) :
 parseTransitAux (transitPrefix τ j ++ rest) acc 0 pos =
  some ((acc ++ τ, j), pos + (transitPrefix τ j).length) := by
 induction τ generalizing acc pos with
 | nil =>
  simp only [transitPrefix, treeCodeWord, List.nil_append, List.append_assoc,
   List.singleton_append, paTAR, zero_add, parseTransitAux]
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp only [hmod, Nat.beq, Bool.false_eq_true, ↓reduceIte, hdiv, List.append_nil,
   List.length_append, List.length_replicate, List.length_singleton, Nat.add_assoc]
 | cons a τ ih =>
  have hrew : transitPrefix (a :: τ) j ++ rest =
   List.replicate (2 * a) false ++ (true :: (transitPrefix τ j ++ rest)) := by
   simp [transitPrefix, treeCodeWord, List.append_assoc]
  rw [hrew, paTAR, zero_add, parseTransitAux]
  have hmod : (2 * a) % 2 = 0 := by omega
  have hdiv : (2 * a) / 2 = a := by omega
  have hih := ih (acc ++ [a]) (pos + 2 * a + 1)
  simp only [hmod, Nat.beq_refl, ↓reduceIte, hdiv, hih, List.append_assoc, List.singleton_append]
  refine congrArg (fun k => some ((acc ++ a :: τ, j), k)) ?_
  simp only [transitPrefix, treeCodeWord, List.length_append, List.length_replicate,
   List.length_cons, List.length_nil]
  omega
private lemma paTAA : ∀ (bs : List Bool) (acc : List ℕ) (run pos : ℕ) {τ : List ℕ} {j off : ℕ},
  parseTransitAux bs acc run pos = some ((τ, j), off) → acc <+: τ
 | [], _, _, _, _, _, _, h => by simp [parseTransitAux] at h
 | false :: bs, acc, run, pos, _, _, _, h =>
  paTAA bs acc (run + 1) (pos + 1) h
 | true :: bs, acc, run, pos, _, _, _, h => by
  simp only [parseTransitAux] at h
  split_ifs at h
  · exact (List.prefix_append acc [run / 2]).trans (paTAA bs (acc ++ [run / 2]) 0 (pos + 1) h)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.1 ▸ List.prefix_refl acc
private lemma paTAE : ∀ (bs : List Bool) (acc : List ℕ) (run pos : ℕ) {τ : List ℕ} {j off : ℕ},
  parseTransitAux bs acc run pos = some ((τ, j), off) →
  ∃ sfx : List Bool,
   treeCodeWord acc ++ List.replicate run false ++ bs = transitPrefix τ j ++ sfx ∧
   off + run = pos + (List.replicate run false ++ bs).length - sfx.length := by
 intro bs
 induction bs with
 | nil => intros _ _ _ _ _ _ h; simp [parseTransitAux] at h
 | cons b bs ih =>
  intro acc run pos τ j off h
  cases b
  · simp only [parseTransitAux] at h
    rcases ih acc (run + 1) (pos + 1) h with ⟨sfx, heq, hoff⟩
    refine ⟨sfx, ?_, ?_⟩
    · have hr : List.replicate (run + 1) false = List.replicate run false ++ [false] :=
       List.replicate_succ'
      simpa [hr, List.append_assoc] using heq
    · simp only [List.length_append, List.length_replicate, List.length_cons] at hoff ⊢; omega
  · simp only [parseTransitAux] at h
    cases hmod : Nat.beq (run % 2) 0
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hrun : 2 * (run / 2) + 1 = run := by
       have : run % 2 ≠ 0 := fun h0 => by rw [h0] at hmod; cases hmod
       omega
      refine ⟨bs, by simp [transitPrefix, hrun, List.append_assoc], by simp; omega⟩
    · simp only [hmod, ↓reduceIte] at h
      rcases ih (acc ++ [run / 2]) 0 (pos + 1) h with ⟨sfx, heq, hoff⟩
      have hrun : 2 * (run / 2) = run := by have := (naBET _ _).mp hmod; omega
      refine ⟨sfx, ?_, ?_⟩
      · simpa [trCWA, treeCodeWord, hrun, List.append_assoc] using heq
      · have hsfx : sfx.length ≤ bs.length := by
         have h1 := congrArg List.length heq
         have h2 : (treeCodeWord (acc ++ [run / 2])).length ≤
          (transitPrefix τ j).length := by
          rcases paTAA bs (acc ++ [run / 2]) 0 (pos + 1) h with ⟨d, rfl⟩
          simp [transitPrefix, trCWA, treeCodeWord]
         simp only [transitPrefix, trCWA, treeCodeWord, List.length_append,
          List.length_replicate, List.length_cons, List.length_nil, zero_add] at h1 h2
         omega
        simp only [List.length_append, List.length_replicate, List.length_cons, zero_add] at hoff ⊢
        omega
private lemma paTS {x : ℕ → Bool} {L : ℕ} {τ : List ℕ} {j off : ℕ}
 (h : parseTransitAux (boolPrefix x L) [] 0 0 = some ((τ, j), off)) :
 off = (transitPrefix τ j).length ∧ off ≤ L ∧
  x = prependBits (transitPrefix τ j) (fun i => x (off + i)) := by
 rcases paTAE (boolPrefix x L) [] 0 0 h with ⟨sfx, heq, hoff⟩
 simp only [treeCodeWord, List.replicate_zero, List.append_nil, List.nil_append, add_zero,
  zero_add, boPL] at heq hoff
 have hlen : (transitPrefix τ j).length + sfx.length = L := by
  have := congrArg List.length heq
  rw [List.length_append, boPL] at this; exact this.symm
 have hoff_eq : off = (transitPrefix τ j).length := by omega
 refine ⟨hoff_eq, by omega, funext fun i => ?_⟩
 by_cases hi : i < (transitPrefix τ j).length
 · have hiL : i < L := by omega
   have hgi := congrArg (fun l => l[i]?) heq
   rw [boPGE? x hiL, List.getElem?_append_left hi] at hgi; simp [prependBits, ← hgi]
 · have hge : (transitPrefix τ j).length ≤ i := Nat.le_of_not_lt hi
   simp only [prependBits, List.getElem?_eq_none hge, hoff_eq]; congr 1; omega
private lemma paTNO {x : ℕ → Bool} {L : ℕ} {τ : List ℕ} {j : ℕ} {z : ℕ → Bool}
 (hx : x = prependBits (transitPrefix τ j) z) (hL : L < (transitPrefix τ j).length) :
 parseTransitAux (boolPrefix x L) [] 0 0 = none := by
 cases hp : parseTransitAux (boolPrefix x L) [] 0 0 with
 | none => rfl
 | some val =>
  rcases val with ⟨⟨τ', j'⟩, off⟩
  rcases paTS hp with ⟨hoff, hle, hx'⟩
  rcases trPI (hx.symm.trans hx') with ⟨rfl, rfl, _⟩
  omega
private lemma paTSO {x : ℕ → Bool} {L : ℕ} {τ : List ℕ} {j : ℕ} {z : ℕ → Bool}
 (hx : x = prependBits (transitPrefix τ j) z) (hL : (transitPrefix τ j).length ≤ L) :
 parseTransitAux (boolPrefix x L) [] 0 0 =
  some ((τ, j), (transitPrefix τ j).length) := by
 have hbp : boolPrefix x L =
  transitPrefix τ j ++ boolPrefix z (L - (transitPrefix τ j).length) := by
  refine List.ext_getElem? fun i => ?_
  by_cases hiL : i < L
  · rw [boPGE? x hiL, hx]
    by_cases hiw : i < (transitPrefix τ j).length
    · simp [prependBits, List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
    · have hge := Nat.le_of_not_lt hiw
      rw [List.getElem?_append_right hge, boPGE? z (by omega)]
      simp [prependBits, List.getElem?_eq_none hge]
  · rw [List.getElem?_eq_none (by rw [boPL]; omega),
     List.getElem?_eq_none (by rw [List.length_append, boPL]; omega)]
 rw [hbp]; simpa using paTAT τ j (boolPrefix z (L - (transitPrefix τ j).length)) [] 0
private lemma trSFL (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) :
 (transitPrefix τ j).length ≤ (transitPrefix (transitStepFwd S τ j).1
  (transitStepFwd S τ j).2).length + 4 := by
 unfold transitStepFwd
 cases hodd : Nat.beq (j % 2) 1
 · simp only [Bool.false_eq_true, ↓reduceIte]
   cases S (τ ++ [(j / 2).unpair.1])
   · simp
   · have hj : 2 * (j / 2) = j := by
      have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
      omega
     have hlt : j / 2 < Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1) := by
      conv_lhs => rw [← Nat.pair_unpair (j / 2)]
      exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
     simp only [↓reduceIte, transitPrefix, List.length_append, List.length_replicate,
      List.length_singleton]
     omega
 · simp only [↓reduceIte]
   have hj : 2 * (j / 2) + 1 = j := by have := (naBET _ _).mp hodd; omega
   cases hrev : τ.reverse with
   | nil => simp
   | cons a revSig =>
    have hτ : τ = revSig.reverse ++ [a] := by
     rw [← List.reverse_reverse τ, hrev, List.reverse_cons]
    cases S τ
    · simp
    · simp only [↓reduceIte]
      cases hm : j / 2 with
      | zero =>
       have hpa : a ≤ Nat.pair a 0 := Nat.left_le_pair a 0
       have hj1 : j = 1 := by omega
       simp only [hτ, hj1, transitPrefix, trCWA, treeCodeWord,
        List.length_append, List.length_replicate, List.length_cons, List.length_nil]
       omega
      | succ m =>
       simp only [transitPrefix, List.length_append, List.length_replicate, List.length_singleton]
       omega
private lemma trSFA (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ)
 (z : ℕ → Bool) (k : ℕ) (hgt : k + 5 < (transitPrefix τ j).length) :
 prependBits (transitPrefix (transitStepFwd S τ j).1 (transitStepFwd S τ j).2) z k =
  prependBits (transitPrefix τ j) z k := by
 have hsame : ∀ (σ : List ℕ) (r₁ r₂ : ℕ) (z₁ z₂ : ℕ → Bool),
  k < (treeCodeWord σ).length + r₁ → k < (treeCodeWord σ).length + r₂ →
  prependBits (treeCodeWord σ ++ List.replicate r₁ false) z₁ k =
   prependBits (treeCodeWord σ ++ List.replicate r₂ false) z₂ k := by
  intro σ r₁ r₂ z₁ z₂ h1 h2
  by_cases hk : k < (treeCodeWord σ).length
  · simp [prependBits, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  · have hge := Nat.le_of_not_lt hk
    have hr1 : k - (treeCodeWord σ).length < r₁ := by omega
    have hr2 : k - (treeCodeWord σ).length < r₂ := by omega
    simp [prependBits, List.getElem?_append_right hge, hr1, hr2]
 have hlen : (transitPrefix τ j).length = (treeCodeWord τ).length + (2 * j + 1) + 1 := by
  simp [transitPrefix]; omega
 unfold transitStepFwd
 cases hodd : Nat.beq (j % 2) 1
 · simp only [Bool.false_eq_true, ↓reduceIte]
   cases S (τ ++ [(j / 2).unpair.1])
   · rfl
   · have hj : 2 * (j / 2) = j := by
      have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
      omega
     have hlt : j / 2 < Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1) := by
      conv_lhs => rw [← Nat.pair_unpair (j / 2)]
      exact Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
     have hlen : (transitPrefix τ j).length = (treeCodeWord τ).length + (2 * j + 1) + 1 := by
      simp [transitPrefix]; omega
     have hgt1 : k + 5 < (treeCodeWord τ).length + (2 * j + 1) + 1 := hlen ▸ hgt
     simp only [↓reduceIte, transitPrefix, prBA]
     simpa only [prBA] using
      hsame τ (2 * (2 * Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1)) + 1)
       (2 * j + 1) (prependBits [true] z) (prependBits [true] z) (by omega) (by omega)
 · simp only [↓reduceIte]
   have hj : 2 * (j / 2) + 1 = j := by have := (naBET _ _).mp hodd; omega
   cases hrev : τ.reverse with
   | nil => rfl
   | cons a revSig =>
    have hτ : τ = revSig.reverse ++ [a] := by
     rw [← List.reverse_reverse τ, hrev, List.reverse_cons]
    cases S τ
    · rfl
    · simp only [↓reduceIte]
      cases hm : j / 2 with
      | zero =>
       have hj1 : j = 1 := by omega
       have hpa : a ≤ Nat.pair a 0 := Nat.left_le_pair a 0
       have hlen' : (transitPrefix τ j).length =
        (treeCodeWord revSig.reverse).length + 2 * a + 5 := by
        simp [hτ, hj1, transitPrefix, trCWA, treeCodeWord]; omega
       have hka : k < (treeCodeWord revSig.reverse).length + 2 * a := by omega
       have hrew : prependBits (transitPrefix τ j) z =
        prependBits (treeCodeWord revSig.reverse ++ List.replicate (2 * a) false)
         (prependBits ([true] ++ List.replicate 3 false ++ [true]) z) := by
        simp [hτ, hj1, transitPrefix, trCWA, treeCodeWord, prBA, List.append_assoc]
       rw [hrew]
       have hrew2 : prependBits (transitPrefix revSig.reverse (2 * Nat.pair a 0)) z k =
        prependBits (treeCodeWord revSig.reverse ++
         List.replicate (2 * (2 * Nat.pair a 0) + 1) false) (prependBits [true] z) k := by
        simp [transitPrefix, prBA, List.append_assoc]
       rw [hrew2]
       exact hsame revSig.reverse _ _ _ _ (by omega) hka
      | succ m =>
       have hlen : (transitPrefix τ j).length =
        (treeCodeWord τ).length + (2 * j + 1) + 1 := by simp [transitPrefix]; omega
       have hgt1 : k + 5 < (treeCodeWord τ).length + (2 * j + 1) + 1 := hlen ▸ hgt
       simp only [transitPrefix, prBA]
       simpa only [prBA] using hsame τ (2 * (2 * m + 1) + 1) (2 * j + 1)
         (prependBits [true] z) (prependBits [true] z) (by omega) (by omega)
private lemma trHMT (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) (z : ℕ → Bool) :
 treeHomeoMap S (prependBits (transitPrefix τ j) z) =
  prependBits (transitPrefix (transitStepFwd S τ j).1 (transitStepFwd S τ j).2) z := by
 funext k; unfold treeHomeoMap
 by_cases hle : (transitPrefix τ j).length ≤ k + 5
 · rw [paTSO rfl hle]; simp only; congr 1; funext i
   have hge : (transitPrefix τ j).length ≤ (transitPrefix τ j).length + i := Nat.le_add_right _ _
   simp [prependBits]
 · rw [paTNO rfl (by omega)]
   exact (trSFA S τ j z k (by omega)).symm
private lemma trHMN (S : List ℕ → Bool) {x : ℕ → Bool}
 (hno : ∀ τ j z, x ≠ prependBits (transitPrefix τ j) z) :
 treeHomeoMap S x = x := by
 funext k; unfold treeHomeoMap
 cases hp : parseTransitAux (boolPrefix x (k + 5)) [] 0 0 with
 | none => rfl
 | some val =>
  rcases val with ⟨⟨τ, j⟩, off⟩
  exact absurd (paTS hp).2.2 (hno τ j _)
private lemma naPLS (a b : ℕ) : Nat.pair a b < (max a b + 1) * (max a b + 1) := by
 rw [Nat.pair]
 set M := max a b
 have ha : a ≤ M := le_max_left a b
 have hb : b ≤ M := le_max_right a b
 have hsq : (M + 1) * (M + 1) = M * M + M + M + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega
 split_ifs with h
 · have h1 : b * b ≤ M * M := Nat.mul_le_mul hb hb; omega
 · have h1 : a * a ≤ M * M := Nat.mul_le_mul ha ha; omega
private lemma trSBA (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ)
 (z : ℕ → Bool) (k : ℕ) (hgt : 4 * (k + 2) * (k + 2) + 6 < (transitPrefix τ j).length) :
 prependBits (transitPrefix (transitStepBwd S τ j).1 (transitStepBwd S τ j).2) z k =
  prependBits (transitPrefix τ j) z k := by
 have hsame : ∀ (σ : List ℕ) (r₁ r₂ : ℕ) (z₁ z₂ : ℕ → Bool),
  k < (treeCodeWord σ).length + r₁ → k < (treeCodeWord σ).length + r₂ →
  prependBits (treeCodeWord σ ++ List.replicate r₁ false) z₁ k =
   prependBits (treeCodeWord σ ++ List.replicate r₂ false) z₂ k := by
  intro σ r₁ r₂ z₁ z₂ h1 h2
  by_cases hk : k < (treeCodeWord σ).length
  · simp [prependBits, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  · have hge := Nat.le_of_not_lt hk
    have hr1 : k - (treeCodeWord σ).length < r₁ := by omega
    have hr2 : k - (treeCodeWord σ).length < r₂ := by omega
    simp [prependBits, List.getElem?_append_right hge, hr1, hr2]
 have hlen : (transitPrefix τ j).length = (treeCodeWord τ).length + (2 * j + 1) + 1 := by
  simp [transitPrefix]; omega
 have hkl : k + 2 ≤ 4 * (k + 2) * (k + 2) := by
  have h1 : 1 * (k + 2) ≤ (4 * (k + 2)) * (k + 2) := Nat.mul_le_mul_right (k + 2) (by omega)
  simpa using h1
 have hklt : k < (treeCodeWord τ).length + (2 * j + 1) := by omega
 unfold transitStepBwd
 cases hodd : Nat.beq (j % 2) 1
 · simp only [Bool.false_eq_true, ↓reduceIte]
   have hj : 2 * (j / 2) = j := by
    have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
    omega
   cases S (τ ++ [(j / 2).unpair.1])
   · rfl
   · simp only [↓reduceIte]
     by_cases hkw : k < (treeCodeWord τ).length
     · cases (j / 2).unpair.2 <;>
        simp [transitPrefix, trCWA, prependBits, List.getElem?_append_left hkw,
         List.getElem?_eq_getElem hkw]
     · have hge := Nat.le_of_not_lt hkw
       have hbig : (k + 1) * (k + 1) < j / 2 := by
        have hlen : (transitPrefix τ j).length = (treeCodeWord τ).length + (2 * j + 1) + 1 := by
         simp [transitPrefix]; omega
        have h4 : 4 * (k + 2) * (k + 2) = 4 * ((k + 2) * (k + 2)) := Nat.mul_assoc _ _ _
        have hsqd : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * k + 3 := by
         simp only [Nat.add_mul, Nat.mul_add]; omega
        have hgt0 : 4 * (k + 2) * (k + 2) + 6 < (treeCodeWord τ).length + (2 * j + 1) + 1 :=
         hlen ▸ hgt
        omega
       have hsq := naPLS (j / 2).unpair.1 (j / 2).unpair.2
       rw [Nat.pair_unpair] at hsq
       have hmax : k + 1 ≤ max (j / 2).unpair.1 (j / 2).unpair.2 := by
        by_contra hnot
        have hle : max (j / 2).unpair.1 (j / 2).unpair.2 + 1 ≤ k + 1 := by omega
        have := Nat.mul_le_mul hle hle; omega
       cases hidx : (j / 2).unpair.2 with
       | zero =>
        rw [hidx, max_eq_left (Nat.zero_le _)] at hmax
        have hrew : prependBits (transitPrefix (τ ++ [(j / 2).unpair.1]) 1) z =
         prependBits (treeCodeWord τ ++ List.replicate (2 * (j / 2).unpair.1) false)
          (prependBits ([true] ++ List.replicate 3 false ++ [true]) z) := by
         simp [transitPrefix, trCWA, treeCodeWord, prBA, List.append_assoc]
        rw [hrew, show prependBits (transitPrefix τ j) z =
         prependBits (treeCodeWord τ ++ List.replicate (2 * j + 1) false)
          (prependBits [true] z) by simp [transitPrefix, prBA]]
        exact hsame τ _ _ _ _ (by omega) hklt
       | succ idx =>
        rw [hidx] at hmax
        have hpa : k ≤ Nat.pair (j / 2).unpair.1 idx := by
         rcases le_max_iff.mp hmax with h1 | h2
         · exact le_trans (by omega) (Nat.left_le_pair _ _)
         · exact le_trans (by omega) (Nat.right_le_pair _ _)
        dsimp only
        simpa [transitPrefix, prBA, List.append_assoc] using
         hsame τ (2 * (2 * Nat.pair (j / 2).unpair.1 idx) + 1)
          (2 * j + 1) (prependBits [true] z) (prependBits [true] z) (by omega) hklt
 · simp only [↓reduceIte]
   have hj : 2 * (j / 2) + 1 = j := by have := (naBET _ _).mp hodd; omega
   cases τ.reverse
   · rfl
   · cases S τ
     · rfl
     · simpa [↓reduceIte, transitPrefix, prBA, List.append_assoc] using
        hsame τ (2 * (2 * (j / 2 + 1) + 1) + 1) (2 * j + 1)
         (prependBits [true] z) (prependBits [true] z) (by omega) hklt
private lemma trHIM (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) (z : ℕ → Bool) :
 treeHomeoInvMap S (prependBits (transitPrefix τ j) z) =
  prependBits (transitPrefix (transitStepBwd S τ j).1 (transitStepBwd S τ j).2) z := by
 funext k; unfold treeHomeoInvMap
 set L := 4 * (k + 2) * (k + 2) + 6
 by_cases hle : (transitPrefix τ j).length ≤ L
 · rw [paTSO rfl hle]; simp only; congr 1; funext i
   have hge : (transitPrefix τ j).length ≤ (transitPrefix τ j).length + i := Nat.le_add_right _ _
   simp [prependBits]
 · rw [paTNO rfl (by omega)]
   exact (trSBA S τ j z k (by omega)).symm
private lemma trHIM1 (S : List ℕ → Bool) {x : ℕ → Bool}
 (hno : ∀ τ j z, x ≠ prependBits (transitPrefix τ j) z) :
 treeHomeoInvMap S x = x := by
 funext k; unfold treeHomeoInvMap
 cases hp : parseTransitAux (boolPrefix x (4 * (k + 2) * (k + 2) + 6)) [] 0 0 with
 | none => rfl
 | some val =>
  rcases val with ⟨⟨τ, j⟩, off⟩
  exact absurd (paTS hp).2.2 (hno τ j _)
private lemma trSLI (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) :
 transitStepBwd S (transitStepFwd S τ j).1 (transitStepFwd S τ j).2 = (τ, j) := by
 unfold transitStepFwd
 cases hodd : Nat.beq (j % 2) 1
 · simp only [Bool.false_eq_true, ↓reduceIte]
   have hj : 2 * (j / 2) = j := by
    have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
    omega
   cases hs : S (τ ++ [(j / 2).unpair.1])
   · simp [transitStepBwd, hodd, hs]
   · simp only [↓reduceIte, transitStepBwd]
     have hm : (2 * Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1)) % 2 = 0 := by omega
     have hd : (2 * Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1)) / 2 =
      Nat.pair (j / 2).unpair.1 ((j / 2).unpair.2 + 1) := by omega
     simp [hm, hd, hs, Nat.pair_unpair, hj]
 · simp only [↓reduceIte]
   have hj : 2 * (j / 2) + 1 = j := by have := (naBET _ _).mp hodd; omega
   cases hrev : τ.reverse with
   | nil => simp [transitStepBwd, hodd, hrev]
   | cons a revSig =>
    have hτ : τ = revSig.reverse ++ [a] := by
     rw [← List.reverse_reverse τ, hrev, List.reverse_cons]
    cases hs : S τ
    · simp [transitStepBwd, hodd, hrev, hs]
    · simp only [↓reduceIte]
      cases hm : j / 2 with
      | zero =>
       have hmod : (2 * Nat.pair a 0) % 2 = 0 := by omega
       have hdiv : (2 * Nat.pair a 0) / 2 = Nat.pair a 0 := by omega
       simp [transitStepBwd, hmod, hdiv, ← hτ, hs]; omega
      | succ m =>
       have hmod : (2 * m + 1) % 2 = 1 := by omega
       have hdiv : (2 * m + 1) / 2 = m := by omega
       simp [transitStepBwd, hmod, hdiv, hrev, hs]; omega
private lemma trSRI (S : List ℕ → Bool) (τ : List ℕ) (j : ℕ) :
 transitStepFwd S (transitStepBwd S τ j).1 (transitStepBwd S τ j).2 = (τ, j) := by
 unfold transitStepBwd
 cases hodd : Nat.beq (j % 2) 1
 · simp only [Bool.false_eq_true, ↓reduceIte]
   have hj : 2 * (j / 2) = j := by
    have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
    omega
   cases hs : S (τ ++ [(j / 2).unpair.1])
   · simp [transitStepFwd, hodd, hs]
   · simp only [↓reduceIte]
     cases hidx : (j / 2).unpair.2 with
     | zero =>
      simp only [transitStepFwd, show 1 % 2 = 1 from rfl, Nat.beq_refl, ↓reduceIte,
       List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
       List.singleton_append, List.reverse_reverse, hs, show 1 / 2 = 0 from rfl,
       Prod.mk.injEq, true_and]
      rw [← hidx, Nat.pair_unpair, hj]
     | succ idx =>
      have hm : (2 * Nat.pair (j / 2).unpair.1 idx) % 2 = 0 := by omega
      have hd : (2 * Nat.pair (j / 2).unpair.1 idx) / 2 = Nat.pair (j / 2).unpair.1 idx := by omega
      simp only [transitStepFwd, hm, Nat.beq, Bool.false_eq_true, ↓reduceIte, hd,
       Nat.unpair_pair, hs, Prod.mk.injEq, true_and]
      rw [← hidx, Nat.pair_unpair, hj]
 · simp only [↓reduceIte]
   have hj : 2 * (j / 2) + 1 = j := by have := (naBET _ _).mp hodd; omega
   cases hrev : τ.reverse with
   | nil => simp [transitStepFwd, hodd, hrev]
   | cons a revSig =>
    cases hs : S τ
    · simp [transitStepFwd, hodd, hrev, hs]
    · have hm : (2 * (j / 2 + 1) + 1) % 2 = 1 := by omega
      have hd : (2 * (j / 2 + 1) + 1) / 2 = j / 2 + 1 := by omega
      simp [transitStepFwd, hm, hd, hrev, hs, hj]

/-- Sharp uniform lookahead `delta = 5` (`16`-Lipschitz regularity) of `treeHomeoMap S` for every
predicate `S : List Nat -> Bool`. -/
theorem treeHomeoMap_lookahead_five (S : List ℕ → Bool) (x y : ℕ → Bool) (k : ℕ)
    (hxy : ∀ i < k + 5, x i = y i) :
    treeHomeoMap S x k = treeHomeoMap S y k := by
 unfold treeHomeoMap; rw [boPEO hxy]
 cases hp : parseTransitAux (boolPrefix y (k + 5)) [] 0 0 with
 | none => exact hxy k (by omega)
 | some val =>
  rcases val with ⟨⟨τ, j⟩, off⟩
  rcases paTS hp with ⟨hoff, _, _⟩
  simp only [prependBits]
  set w := transitPrefix (transitStepFwd S τ j).1 (transitStepFwd S τ j).2
  cases hw : w[k]? with
  | some b => rfl
  | none =>
   have hge : w.length ≤ k := List.getElem?_eq_none_iff.mp hw
   have hbd : (transitPrefix τ j).length ≤ w.length + 4 := trSFL S τ j
   have hoff_eq : off = (transitPrefix τ j).length := (paTS hp).1
   exact hxy (off + (k - w.length)) (by omega)

/-- `treeHomeoInvMap S` is a left inverse to `treeHomeoMap S` on `{0, 1}^Nat`. -/
theorem treeHomeoMap_left_inv (S : List ℕ → Bool) :
    Function.LeftInverse (treeHomeoInvMap S) (treeHomeoMap S) := fun x => by
  by_cases htr : ∃ τ j z, x = prependBits (transitPrefix τ j) z
  · rcases htr with ⟨τ, j, z, rfl⟩
    rw [trHMT, trHIM, trSLI]
  · push Not at htr
    rw [trHMN S htr, trHIM1 S htr]

/-- `treeHomeoInvMap S` is a right inverse to `treeHomeoMap S` on `{0, 1}^Nat`. -/
theorem treeHomeoMap_right_inv (S : List ℕ → Bool) :
    Function.RightInverse (treeHomeoInvMap S) (treeHomeoMap S) := fun x => by
  by_cases htr : ∃ τ j z, x = prependBits (transitPrefix τ j) z
  · rcases htr with ⟨τ, j, z, rfl⟩
    rw [trHIM, trHMT, trSRI]
  · push Not at htr
    rw [trHIM1 S htr, trHMN S htr]

/-- Continuity of `treeHomeoMap S` on `{0, 1}^Nat` with the product topology. -/
theorem continuous_treeHomeoMap (S : List ℕ → Bool) : Continuous (treeHomeoMap S) :=
  continuous_pi fun k => continuous_iff_continuousAt.mpr fun x => by
    rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
    exact Filter.mem_of_superset ((isOC x (k + 5)).mem_nhds fun _ _ => rfl)
      fun y hy => treeHomeoMap_lookahead_five S y x k hy

/-- Continuity of `treeHomeoInvMap S` on `{0, 1}^Nat` with the product topology. -/
theorem continuous_treeHomeoInvMap (S : List ℕ → Bool) : Continuous (treeHomeoInvMap S) := by
 rw [continuous_iff_isClosed]; intro K hK
 have heq : treeHomeoInvMap S ⁻¹' K = treeHomeoMap S '' K := by
  ext y; constructor
  · intro hy; exact ⟨treeHomeoInvMap S y, hy, treeHomeoMap_right_inv S y⟩
  · rintro ⟨x, hx, rfl⟩; rwa [Set.mem_preimage, treeHomeoMap_left_inv S x]
 rw [heq]; exact (hK.isCompact.image (continuous_treeHomeoMap S)).isClosed

/-- The heteroclinic Cantor self-homeomorphism `f_S : (Nat -> Bool) ~_t (Nat -> Bool)` associated
to a Boolean predicate `S : List Nat -> Bool`. -/
def treeHomeo (S : List ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := treeHomeoMap S
  invFun := treeHomeoInvMap S
  left_inv := treeHomeoMap_left_inv S
  right_inv := treeHomeoMap_right_inv S
  continuous_toFun := continuous_treeHomeoMap S
  continuous_invFun := continuous_treeHomeoInvMap S

/-- Sharpness of the uniform lookahead constant `delta = 5`: lookahead `4` fails for the two-node
even-child rooted tree `S = {[], [0]}` at coordinate `k = 0`. -/
theorem not_treeHomeo_lookahead_four :
    ∃ S : List ℕ → Bool, IsEvenChildTree S ∧
      ∃ (x y : ℕ → Bool) (k : ℕ),
        (∀ i < k + 4, x i = y i) ∧ treeHomeo S x k ≠ treeHomeo S y k := by
 let S : List ℕ → Bool := fun u =>
  match u with
  | [] => true
  | [0] => true
  | _ => false
 have hS : IsEvenChildTree S := by
  refine ⟨⟨rfl, fun u a h => ?_⟩, fun u a h => ?_⟩
  · cases u with
    | nil => rfl
    | cons b v => cases v <;> simp [S] at h
  · cases u with
    | nil =>
     cases a with
     | zero => rfl
     | succ a => simp [S] at h
    | cons b v => cases v <;> simp [S] at h
 let x : ℕ → Bool := prependBits (transitPrefix [0] 1) (fun _ => false)
 let y : ℕ → Bool := treeVertexPoint [0]
 refine ⟨S, hS, x, y, 0, fun i hi => ?_, ?_⟩
 · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
   rcases this with rfl | rfl | rfl | rfl <;> rfl
 · have hx : treeHomeo S x 0 = false := by change treeHomeoMap S x 0 = false; rw [trHMT]; rfl
   have hy : treeHomeo S y 0 = true := by
    change treeHomeoMap S y 0 = true
    have hno : ∀ τ j z, y ≠ prependBits (transitPrefix τ j) z := by
     intro τ j z heq
     cases τ with
     | nil =>
      have := congrFun heq 0; simp [y, treeVertexPoint, treeCodeWord, transitPrefix,
       prependBits] at this
     | cons a τ =>
      cases a with
      | zero =>
       cases τ with
       | nil =>
        have := congrFun heq (2 * j + 2)
        have hl : (transitPrefix [0] j).length = 2 * j + 3 := by simp [transitPrefix, treeCodeWord]
        simp [y, treeVertexPoint, treeCodeWord, transitPrefix, prependBits] at this
       | cons b τ =>
        have := congrFun heq (2 * b + 1)
        simp [y, treeVertexPoint, treeCodeWord, transitPrefix, prependBits] at this
      | succ a =>
       have := congrFun heq 0
       simp [y, treeVertexPoint, treeCodeWord, transitPrefix, prependBits] at this
    rw [trHMN S hno]; rfl
   rw [hx, hy]; exact Bool.false_ne_true

private def chB (σ : List ℕ) (a : ℕ) : ℤ → List ℕ × ℕ
 | Int.ofNat n => (σ, 2 * Nat.pair a n)
 | Int.negSucc m => (σ ++ [a], 2 * m + 1)
private lemma trSFC {S : List ℕ → Bool} {σ : List ℕ} {a : ℕ} (ha : S (σ ++ [a]) = true) (t : ℤ) :
 transitStepFwd S (chB σ a t).1 (chB σ a t).2 = chB σ a (t + 1) := by
 cases t with
 | ofNat n =>
  have hm : (2 * Nat.pair a n) % 2 = 0 := by omega
  have hd : (2 * Nat.pair a n) / 2 = Nat.pair a n := by omega
  simp [chB, transitStepFwd, hm, hd, ha]; rfl
 | negSucc m =>
  have hm : (2 * m + 1) % 2 = 1 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  cases m with
  | zero => simp [chB, transitStepFwd, hm, hd, ha]
  | succ m =>
   have hneg : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
   rw [hneg]; simp [chB, transitStepFwd, hm, hd, ha]
private lemma trHIC {S : List ℕ → Bool} {σ : List ℕ} {a : ℕ}
 (ha : S (σ ++ [a]) = true) (t : ℤ) (z : ℕ → Bool) (n : ℕ) :
 ((treeHomeo S)^[n]) (prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z) =
  prependBits (transitPrefix (chB σ a (t + n)).1 (chB σ a (t + n)).2) z := by
 induction n generalizing t with
 | zero => simp
 | succ n ih =>
  rw [Function.iterate_succ_apply]; change ((treeHomeo S)^[n]) (treeHomeoMap S _) = _
  rw [trHMT, trSFC ha t, ih (t + 1)]
  have heq : t + 1 + (n : ℤ) = t + ((n + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [heq]
private lemma trHSI {S : List ℕ → Bool} {σ : List ℕ} {a : ℕ}
 (ha : S (σ ++ [a]) = true) (t : ℤ) (z : ℕ → Bool) (n : ℕ) :
 ((treeHomeo S).symm^[n]) (prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z) =
  prependBits (transitPrefix (chB σ a (t - n)).1 (chB σ a (t - n)).2) z := by
 induction n generalizing t with
 | zero => simp
 | succ n ih =>
  rw [Function.iterate_succ_apply]
  have hbwd : (treeHomeo S).symm (prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z) =
   prependBits (transitPrefix (chB σ a (t - 1)).1 (chB σ a (t - 1)).2) z := by
   refine (treeHomeo S).injective ?_
   rw [Homeomorph.apply_symm_apply]; change _ = treeHomeoMap S _
   rw [trHMT, trSFC ha (t - 1), sub_add_cancel]
  rw [hbwd, ih (t - 1)]
  have heq : t - 1 - (n : ℤ) = t - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [heq]
private lemma poT (S : List ℕ → Bool) (x : ℕ → Bool) :
 treeHomeo S x = x ∨ ∃ (σ : List ℕ) (a : ℕ) (t : ℤ) (z : ℕ → Bool), S (σ ++ [a]) = true ∧
   x = prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z := by
 by_cases htr : ∃ τ j z, x = prependBits (transitPrefix τ j) z
 · rcases htr with ⟨τ, j, z, rfl⟩
   by_cases hodd : j % 2 = 1
   · have hj : j = 2 * (j / 2) + 1 := by omega
     cases hrev : τ.reverse with
     | nil =>
      left; change treeHomeoMap S _ = _; rw [trHMT]; simp [transitStepFwd, hodd, hrev]
     | cons a revSig =>
      have hτ : τ = revSig.reverse ++ [a] := by
       rw [← List.reverse_reverse τ, hrev, List.reverse_cons]
      cases hs : S τ
      · left; change treeHomeoMap S _ = _; rw [trHMT]; simp [transitStepFwd, hodd, hrev, hs]
      · right
        refine ⟨revSig.reverse, a, Int.negSucc (j / 2), z, hτ ▸ hs, ?_⟩
        simp [chB, ← hτ, ← hj]
   · have hj : j = 2 * (j / 2) := by omega
     have hnb : Nat.beq (j % 2) 1 = false := by
      cases hc : Nat.beq (j % 2) 1; · rfl
      exact absurd ((naBET _ _).mp hc) hodd
     cases hs : S (τ ++ [(j / 2).unpair.1])
     · left; change treeHomeoMap S _ = _; rw [trHMT]; simp [transitStepFwd, hnb, hs]
     · right
       refine ⟨τ, (j / 2).unpair.1, Int.ofNat (j / 2).unpair.2, z, hs, ?_⟩
       simp [chB, Nat.pair_unpair, ← hj]
 · push Not at htr
   left; exact trHMN S htr
private lemma teCBP (σ : List ℕ) (a : ℕ) (t : ℤ) (z : ℕ → Bool) : Filter.Tendsto
  (fun n : ℕ =>
   prependBits (transitPrefix (chB σ a (t + n)).1 (chB σ a (t + n)).2) z)
  Filter.atTop (nhds (treeVertexPoint σ)) := by
 rw [tendsto_pi_nhds]; intro i; rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
 refine ⟨Int.toNat (i - t) + 1, fun n hn => ?_⟩
 have hpos : 0 ≤ t + n := by omega
 have hge : (i : ℤ) ≤ t + n := by omega
 obtain ⟨m, hm⟩ : ∃ m : ℕ, t + (n : ℤ) = (m : ℤ) := Int.eq_ofNat_of_zero_le hpos
 have him : i ≤ m := by omega
 have hpm : m ≤ Nat.pair a m := Nat.right_le_pair a m
 rw [hm]; simp only [chB, transitPrefix, treeVertexPoint]
 by_cases hiw : i < (treeCodeWord σ).length
 · simp [prependBits, List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
 · have hgew := Nat.le_of_not_lt hiw
   have hlt : i - (treeCodeWord σ).length < 2 * (2 * Nat.pair a m) + 1 := by omega
   have hlt2 : i < (treeCodeWord σ ++ List.replicate (2 * (2 * Nat.pair a m) + 1) false).length :=
    by simp; omega
   simp [prependBits, -List.append_assoc, List.getElem?_append_left hlt2,
    List.getElem?_append_right hgew, hlt, List.getElem?_eq_none hgew]
private lemma teCBN (σ : List ℕ) (a : ℕ) (t : ℤ) (z : ℕ → Bool) : Filter.Tendsto
  (fun n : ℕ =>
   prependBits (transitPrefix (chB σ a (t - n)).1 (chB σ a (t - n)).2) z)
  Filter.atTop (nhds (treeVertexPoint (σ ++ [a]))) := by
 rw [tendsto_pi_nhds]; intro i; rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
 refine ⟨Int.toNat (t + i + 2), fun n hn => ?_⟩
 obtain ⟨m, hm⟩ : ∃ m : ℕ, t - n = Int.negSucc m := ⟨Int.toNat (-(t - n) - 1), by omega⟩
 have him : i ≤ m := by omega
 rw [hm]; simp only [chB, transitPrefix, treeVertexPoint]
 by_cases hiw : i < (treeCodeWord (σ ++ [a])).length
 · simp [prependBits, List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
 · have hgew := Nat.le_of_not_lt hiw
   have hlt : i - (treeCodeWord (σ ++ [a])).length < 2 * (2 * m + 1) + 1 := by omega
   have hlt2 : i < (treeCodeWord (σ ++ [a]) ++
    List.replicate (2 * (2 * m + 1) + 1) false).length := by simp; omega
   simp [prependBits, -List.append_assoc, List.getElem?_append_left hlt2,
    List.getElem?_append_right hgew, hlt, List.getElem?_eq_none hgew]
private lemma trVPF (S : List ℕ → Bool) (σ : List ℕ) :
 treeHomeo S (treeVertexPoint σ) = treeVertexPoint σ := by
 refine trHMN S fun τ j z h => ?_
 induction σ generalizing τ with
 | nil =>
  have := congrFun h (2 * j + 1)
  cases τ with
  | nil => simp [treeVertexPoint, treeCodeWord, transitPrefix, prependBits] at this
  | cons b τ =>
   have := congrFun h (2 * b)
   simp [treeVertexPoint, treeCodeWord, transitPrefix, prependBits] at this
 | cons a σ ih =>
  cases τ with
  | nil =>
   have h' : prependBits (List.replicate (2 * a) false ++ [true]) (treeVertexPoint σ) =
    prependBits (List.replicate (2 * j + 1) false ++ [true]) z := by
    simpa [treeVertexPoint, treeCodeWord, transitPrefix, ← prBA, List.append_assoc] using h
   have := (prBRI h').1; omega
  | cons b τ =>
   have h' : prependBits (List.replicate (2 * a) false ++ [true]) (treeVertexPoint σ) =
    prependBits (List.replicate (2 * b) false ++ [true])
     (prependBits (transitPrefix τ j) z) := by
    simpa [treeVertexPoint, treeCodeWord, transitPrefix, ← prBA, List.append_assoc] using h
   exact ih τ (prBRI h').2

/-- Asymptotic fixedness of `treeHomeo S`: every orbit converges in both time directions to fixed
points, every periodic point is a fixed point, and the non-wandering set coincides with the fixed-
point set. -/
theorem treeHomeo_asymptotically_fixed (S : List ℕ → Bool) :
    (∀ x : ℕ → Bool, ∃ p q : ℕ → Bool,
      treeHomeo S p = p ∧ treeHomeo S q = q ∧
      Filter.Tendsto (fun n : ℕ => ((treeHomeo S).symm^[n]) x) Filter.atTop (nhds p) ∧
      Filter.Tendsto (fun n : ℕ => ((treeHomeo S)^[n]) x) Filter.atTop (nhds q)) ∧
    (∀ (x : ℕ → Bool) (n : ℕ), 1 ≤ n → ((treeHomeo S)^[n]) x = x → treeHomeo S x = x) ∧
    (∀ x : ℕ → Bool, IsNonWanderingPt (treeHomeo S) x ↔ treeHomeo S x = x) := by
 have hfix_iter : ∀ {x : ℕ → Bool}, treeHomeo S x = x →
  (∀ n, ((treeHomeo S)^[n]) x = x) ∧ (∀ n, ((treeHomeo S).symm^[n]) x = x) := fun {x} hx => by
  have hxs : (treeHomeo S).symm x = x := (treeHomeo S).injective (by simp [hx])
  refine ⟨fun n => ?_, fun n => ?_⟩
  · induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hx]
  · induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hxs]
 refine ⟨fun x => ?_, fun x n hn hper => ?_, fun x => ?_⟩
 · rcases poT S x with hfix | ⟨σ, a, t, z, ha, rfl⟩
   · exact ⟨x, x, hfix, hfix, by simp only [(hfix_iter hfix).2]; exact tendsto_const_nhds,
      by simp only [(hfix_iter hfix).1]; exact tendsto_const_nhds⟩
   · refine ⟨treeVertexPoint (σ ++ [a]), treeVertexPoint σ, trVPF S _, trVPF S _, ?_, ?_⟩
     · simp only [trHSI ha t z]; exact teCBN σ a t z
     · simp only [trHIC ha t z]; exact teCBP σ a t z
 · rcases poT S x with hfix | ⟨σ, a, t, z, ha, rfl⟩
   · exact hfix
   · rw [trHIC ha t z n] at hper
     rcases trPI hper with ⟨h1, h2, _⟩
     cases t with
     | ofNat m =>
      have : Int.ofNat m + (n : ℤ) = Int.ofNat (m + n) := rfl
      rw [this] at h2; simp only [chB] at h2
      have hp : Nat.pair a (m + n) = Nat.pair a m := by omega
      have := congrArg (fun w => w.unpair.2) hp
      simp only [Nat.unpair_pair] at this; omega
     | negSucc m =>
      cases ht2 : Int.negSucc m + (n : ℤ) with
      | ofNat k =>
       rw [ht2] at h2; simp only [chB] at h2; omega
      | negSucc k =>
       rw [ht2] at h2; simp only [chB] at h2; omega
 · refine ⟨fun hnw => ?_, fun hfix U _ hxU => ⟨1, le_rfl, x, hxU, by simpa using hfix.symm ▸ hxU⟩⟩
   rcases poT S x with hfix | ⟨σ, a, t, z, ha, rfl⟩
   · exact hfix
   · set w := transitPrefix (chB σ a t).1 (chB σ a t).2
     let U : Set (ℕ → Bool) := {y | ∀ i < w.length, y i = prependBits w z i}
     rcases hnw U (isOC _ w.length) (fun _ _ => rfl) with ⟨n, hn, y, hyU, hfyU⟩
     have hy_form : ∃ z', y = prependBits w z' :=
      ⟨fun i => y (w.length + i), funext fun i => by
       by_cases hi : i < w.length
       · rw [hyU i hi]; simp [prependBits, List.getElem?_eq_getElem hi]
       · simp only [prependBits, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
         congr 1; omega⟩
     rcases hy_form with ⟨z', rfl⟩
     have hfy_form : ∃ z'', ((treeHomeo S)^[n]) (prependBits w z') = prependBits w z'' :=
      ⟨fun i => ((treeHomeo S)^[n]) (prependBits w z') (w.length + i), funext fun i => by
       by_cases hi : i < w.length
       · rw [hfyU i hi]; simp [prependBits, List.getElem?_eq_getElem hi]
       · simp only [prependBits, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
         exact congrArg (((treeHomeo S)^[n]) (prependBits w z')) (by omega)⟩
     rcases hfy_form with ⟨z'', hfz⟩
     rw [trHIC ha t z' n] at hfz
     rcases trPI hfz with ⟨_, h2, _⟩
     cases t with
     | ofNat m =>
      have : Int.ofNat m + (n : ℤ) = Int.ofNat (m + n) := rfl
      rw [this] at h2; simp only [chB] at h2
      have := congrArg (fun q => q.unpair.2) (show Nat.pair a (m + n) = Nat.pair a m by omega)
      simp only [Nat.unpair_pair] at this; omega
     | negSucc m =>
      cases ht2 : Int.negSucc m + (n : ℤ) with
      | ofNat k => rw [ht2] at h2; simp only [chB] at h2; omega
      | negSucc k => rw [ht2] at h2; simp only [chB] at h2; omega

private def paCG : List Bool → List ℕ → ℕ → List ℕ × ℕ
 | [], acc, run => (acc.dropLast, (acc.getLast?).getD run)
 | false :: bs, acc, run => paCG bs acc (run + 1)
 | true :: bs, acc, run => paCG bs (acc ++ [run / 2]) 0

/-- Uniform linear clopen-partition orbit complexity (hence zero Bowen-Dinaburg topological
entropy) of `treeHomeo S`: for every resolution `r` and horizon `N >= 1`, the set of length-`N`
forward cylinder-`r` orbit traces has cardinality at most `2^r + 2^(2r + 1) * (2r + N)`, uniformly
over all predicates `S : List Nat -> Bool`. -/
theorem treeHomeo_linear_orbit_complexity (S : List ℕ → Bool) (r : ℕ) :
    (∀ N : ℕ, 1 ≤ N →
      ∃ F : Finset (List (List Bool)),
        (∀ x : ℕ → Bool, orbitTrace (treeHomeo S) r N x ∈ F) ∧
        F.card ≤ 2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N)) ∧
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N)) ^ q < 2 ^ (p * N)) := by
 have hcard_bl : ∀ m : ℕ, (alBL m).toFinset.card ≤ 2 ^ m := fun m => by
  induction m with
  | zero => simp [alBL]
  | succ m ih =>
   refine le_trans (List.toFinset_card_le _) ?_
   have hlen : ∀ k, (alBL k).length = 2 ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ihk =>
     simp only [alBL, List.length_flatMap]
     have hsum : List.sum (List.map (fun u : List Bool =>
      ([u ++ [false], u ++ [true]] : List (List Bool)).length) (alBL k)) =
      2 * (alBL k).length := by
      induction alBL k with
      | nil => rfl
      | cons _ xs ihx => simp; omega
     rw [hsum, ihk, Nat.pow_succ, Nat.mul_comm]
   exact le_of_eq (hlen (m + 1))
 refine ⟨fun N _ => ?_, fun p q hp hq => ?_⟩
 · let B_r := (alBL r).toFinset
   let B_r1 := (alBL (r + 1)).toFinset
   let constF : Finset (List (List Bool)) := B_r.image fun u => List.replicate N u
   let parseChain : List Bool → List ℕ × ℕ := fun v => paCG v [] 0
   let actF : Finset (List (List Bool)) :=
    ((B_r1 ×ˢ B_r) ×ˢ Finset.range (2 * r + N)).image fun item =>
     let sa := parseChain item.1.1
     let z := paBL item.1.2
     let t : ℤ := (item.2 : ℤ) - ((r + N : ℕ) : ℤ)
     orbitTrace (treeHomeo S) r N
      (prependBits (transitPrefix (chB sa.1 sa.2 t).1 (chB sa.1 sa.2 t).2) z)
   refine ⟨constF ∪ actF, fun x => ?_, ?_⟩
   · rcases poT S x with hfix | ⟨σ, a, t, z, ha, rfl⟩
     · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨boolPrefix x r,
        List.mem_toFinset.mpr (meABL.mpr (boPL x r)), ?_⟩)
       have hit : ∀ m, ((treeHomeo S)^[m]) x = x := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
       refine List.ext_getElem (by simp [orbitTrace]) fun m h1 h2 => ?_
       simp [orbitTrace, hit]
     · have hconst_of_all : ∀ u : List Bool, u.length = r →
        (∀ m < N, boolPrefix (((treeHomeo S)^[m])
         (prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z)) r = u) →
        orbitTrace (treeHomeo S) r N
         (prependBits (transitPrefix (chB σ a t).1 (chB σ a t).2) z) ∈ constF :=
        fun u hu hall => Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr (meABL.mpr hu),
         List.ext_getElem (by simp [orbitTrace]) fun m h1 h2 => by
          simp only [List.getElem_replicate, orbitTrace, List.getElem_map, List.getElem_range]
          exact (hall m (by
           simpa only [orbitTrace, List.length_map, List.length_range] using h2)).symm⟩
       have hbp_pos : ∀ k : ℕ, r ≤ k →
        boolPrefix (prependBits (transitPrefix (chB σ a (Int.ofNat k)).1
         (chB σ a (Int.ofNat k)).2) z) r = boolPrefix (treeVertexPoint σ) r := by
        intro k hkr
        refine boPEO fun i hi => ?_
        have hpk : k ≤ Nat.pair a k := Nat.right_le_pair a k
        simp only [chB, transitPrefix, treeVertexPoint]
        by_cases hiw : i < (treeCodeWord σ).length
        · simp [prependBits, List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
        · have hge := Nat.le_of_not_lt hiw
          have hlt : i - (treeCodeWord σ).length < 2 * (2 * Nat.pair a k) + 1 := by omega
          have hlt2 : i < (treeCodeWord σ ++
           List.replicate (2 * (2 * Nat.pair a k) + 1) false).length := by simp; omega
          rw [List.append_assoc, prependBits, List.getElem?_append_right hge,
           List.getElem?_append_left (by rw [List.length_replicate]; exact hlt),
           List.getElem?_replicate, if_pos hlt]
          simp [prependBits, List.getElem?_eq_none hge]
       have hbp_neg : ∀ k : ℕ, r ≤ k + 1 →
        boolPrefix (prependBits (transitPrefix (chB σ a (Int.negSucc k)).1
         (chB σ a (Int.negSucc k)).2) z) r =
         boolPrefix (treeVertexPoint (σ ++ [a])) r := by
        intro k hkr
        refine boPEO fun i hi => ?_
        simp only [chB, transitPrefix, treeVertexPoint]
        by_cases hiw : i < (treeCodeWord (σ ++ [a])).length
        · simp [prependBits, List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
        · have hge := Nat.le_of_not_lt hiw
          have hlt : i - (treeCodeWord (σ ++ [a])).length < 2 * (2 * k + 1) + 1 := by omega
          have hlt2 : i < (treeCodeWord (σ ++ [a]) ++
           List.replicate (2 * (2 * k + 1) + 1) false).length := by simp; omega
          rw [List.append_assoc, prependBits, List.getElem?_append_right hge,
           List.getElem?_append_left (by rw [List.length_replicate]; exact hlt),
           List.getElem?_replicate, if_pos hlt]
          simp [prependBits, List.getElem?_eq_none hge]
       by_cases hwlong : r ≤ (treeCodeWord σ).length + 2 * a
       · refine Finset.mem_union_left _ (hconst_of_all (boolPrefix (treeVertexPoint σ) r)
          (boPL _ r) fun m _ => ?_)
         rw [trHIC ha t z m]
         refine boPEO fun i hi => ?_
         by_cases hiw : i < (treeCodeWord σ).length
         · cases t + m <;>
            simp [chB, transitPrefix, trCWA, treeVertexPoint, prependBits,
             List.getElem?_append_left hiw, List.getElem?_eq_getElem hiw]
         · have hge := Nat.le_of_not_lt hiw
           cases t + m with
           | ofNat k =>
            have hpa : a ≤ Nat.pair a k := Nat.left_le_pair a k
            have hlt : i - (treeCodeWord σ).length < 2 * (2 * Nat.pair a k) + 1 := by omega
            have hlt2 : i < (treeCodeWord σ ++
             List.replicate (2 * (2 * Nat.pair a k) + 1) false).length := by simp; omega
            simp [chB, transitPrefix, treeVertexPoint, prependBits, -List.append_assoc,
             List.getElem?_append_left hlt2, List.getElem?_append_right hge, hlt,
             List.getElem?_eq_none hge]
           | negSucc k =>
            have hlt : i - (treeCodeWord σ).length < 2 * a := by omega
            have hlt2 : i < (treeCodeWord σ ++ List.replicate (2 * a) false).length := by
             simp; omega
            have hrew : transitPrefix (σ ++ [a]) (2 * k + 1) =
             (treeCodeWord σ ++ List.replicate (2 * a) false) ++
              (true :: (List.replicate (2 * (2 * k + 1) + 1) false ++ [true])) := by
             simp [transitPrefix, trCWA, treeCodeWord, List.append_assoc]
            simp [chB, hrew, treeVertexPoint, prependBits, -List.append_assoc,
             List.getElem?_append_left hlt2, List.getElem?_append_right hge, hlt,
             List.getElem?_eq_none hge]
       · by_cases hthi : (r : ℤ) ≤ t
         · refine Finset.mem_union_left _ (hconst_of_all (boolPrefix (treeVertexPoint σ) r)
            (boPL _ r) fun m _ => ?_)
           rw [trHIC ha t z m]
           obtain ⟨k, hk⟩ : ∃ k : ℕ, t + (m : ℤ) = (k : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
           rw [hk]; exact hbp_pos k (by omega)
         · by_cases htlo : t < -((r + N : ℕ) : ℤ)
           · refine Finset.mem_union_left _ (hconst_of_all
              (boolPrefix (treeVertexPoint (σ ++ [a])) r) (boPL _ r) fun m hm => ?_)
             rw [trHIC ha t z m]
             obtain ⟨k, hk⟩ : ∃ k : ℕ, t + m = Int.negSucc k :=
              ⟨Int.toNat (-(t + m) - 1), by omega⟩
             rw [hk]; exact hbp_neg k (by omega)
           · refine Finset.mem_union_right _ ?_
             have hlen_sa : (treeCodeWord (σ ++ [a])).length ≤ r + 1 := by
              simp [trCWA, treeCodeWord]; omega
             let v : List Bool := treeCodeWord (σ ++ [a]) ++
              List.replicate (r + 1 - (treeCodeWord (σ ++ [a])).length) false
             have hvl : v.length = r + 1 := by simp [v]; omega
             have hgo_run : ∀ (c : ℕ) (bs : List Bool) (acc : List ℕ) (run : ℕ),
              paCG (List.replicate c false ++ bs) acc run =
               paCG bs acc (run + c) := by
              intro c; induction c with
              | zero => simp
              | succ c ih =>
               intro bs acc run; simp only [List.replicate_succ, List.cons_append, paCG, ih]
               congr 1; omega
             have hgo_cw : ∀ (u : List ℕ) (rem : ℕ) (acc : List ℕ),
              paCG (treeCodeWord u ++ List.replicate rem false) acc 0 =
               ((acc ++ u).dropLast, (acc ++ u).getLast?.getD rem) := by
              intro u; induction u with
              | nil =>
               intro rem acc
               have hr := hgo_run rem [] acc 0; rw [List.append_nil] at hr
               rw [treeCodeWord, List.nil_append, hr, zero_add, List.append_nil]; rfl
              | cons b u ih =>
               intro rem acc
               have hrew : treeCodeWord (b :: u) ++ List.replicate rem false =
                List.replicate (2 * b) false ++
                 (true :: (treeCodeWord u ++ List.replicate rem false)) := by
                simp [treeCodeWord, List.append_assoc]
               rw [hrew, hgo_run, zero_add, paCG, show 2 * b / 2 = b by omega, ih]
               simp [List.append_assoc]
             have hpc : parseChain v = (σ, a) := by dsimp only [parseChain, v]; rw [hgo_cw]; simp
             let idx : ℕ := Int.toNat (t + ((r + N : ℕ) : ℤ))
             have hidx_lt : idx < 2 * r + N := by omega
             have ht_eq : (idx : ℤ) - ((r + N : ℕ) : ℤ) = t := by omega
             refine Finset.mem_image.mpr ⟨((v, boolPrefix z r), idx),
              Finset.mem_product.mpr ⟨Finset.mem_product.mpr
               ⟨List.mem_toFinset.mpr (meABL.mpr hvl),
                List.mem_toFinset.mpr (meABL.mpr (boPL z r))⟩,
               Finset.mem_range.mpr hidx_lt⟩, ?_⟩
             simp only [hpc, ht_eq, orbitTrace]
             refine List.map_congr_left fun m _ => ?_
             rw [trHIC ha t _ m, trHIC ha t z m]
             refine boPEO fun i hi => ?_
             set w := transitPrefix (chB σ a (t + m)).1 (chB σ a (t + m)).2
             by_cases hiw : i < w.length
             · simp [prependBits, List.getElem?_eq_getElem hiw]
             · have hge := Nat.le_of_not_lt hiw
               have hsub : i - w.length < r := by omega
               simp [prependBits, List.getElem?_eq_none hge, paBL, boPGE? z hsub]
   · have hc1 : constF.card ≤ 2 ^ r := le_trans Finset.card_image_le (hcard_bl r)
     have hc2 : actF.card ≤ 2 ^ (2 * r + 1) * (2 * r + N) := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_range]
      have hmul : B_r1.card * B_r.card ≤ 2 ^ (2 * r + 1) := by
       calc B_r1.card * B_r.card ≤ 2 ^ (r + 1) * 2 ^ r :=
        Nat.mul_le_mul (hcard_bl (r + 1)) (hcard_bl r)
        _ = 2 ^ (2 * r + 1) := by rw [← Nat.pow_add]; congr 1; omega
      exact Nat.mul_le_mul_right (2 * r + N) hmul
     exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hc1 hc2)
 · have hlin_lt : ∀ m : ℕ, m < 2 ^ m := fun m => Nat.lt_two_pow_self
   let C := 2 * r + 4
   let N₀ := max (2 * r + 1) (2 ^ (q * (C + 2)))
   refine ⟨N₀, fun N hN => ?_⟩
   have hNr : 2 * r + 1 ≤ N := le_trans (le_max_left _ _) hN
   have hNbig : 2 ^ (q * (C + 2)) ≤ N := le_trans (le_max_right _ _) hN
   have hbase : 2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N) ≤ 2 ^ C * N := by
    have h1 : 2 ^ r ≤ 2 ^ (2 * r + 1) * N :=
     le_trans (Nat.pow_le_pow_right (by omega) (show r ≤ 2 * r + 1 by omega))
      (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 2 * r + N ≤ 2 * N := by omega
    have h3 : 2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N) ≤ 3 * 2 ^ (2 * r + 1) * N := by
     calc 2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N)
      ≤ 2 ^ (2 * r + 1) * N + 2 ^ (2 * r + 1) * (2 * N) :=
       Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
      _ = 3 * 2 ^ (2 * r + 1) * N := by
       set P := 2 ^ (2 * r + 1)
       calc P * N + P * (2 * N) = P * (N + 2 * N) := (Nat.mul_add P N (2 * N)).symm
        _ = P * (3 * N) := by congr 1; omega
        _ = 3 * P * N := by rw [← Nat.mul_assoc, Nat.mul_comm P 3]
    have h4 : 3 * 2 ^ (2 * r + 1) ≤ 2 ^ C := by
     have hc : C = (2 * r + 1) + 3 := by omega
     rw [hc, Nat.pow_add (2 : ℕ) (2 * r + 1) 3]
     change 3 * 2 ^ (2 * r + 1) ≤ 2 ^ (2 * r + 1) * 8; omega
    exact le_trans h3 (Nat.mul_le_mul_right N h4)
   have hk_ex : ∃ k : ℕ, q * (C + 2) ≤ k ∧ 2 ^ k ≤ N ∧ N < 2 ^ (k + 1) := by
    have hpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hNbig
    have hlog : ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) := by
     intro m hm; induction m using Nat.strong_induction_on with
     | h m ih =>
      by_cases h1 : m = 1
      · exact ⟨0, by omega, by change m < 2; omega⟩
      · rcases ih (m / 2) (by omega) (by omega) with ⟨j, hj1, hj2⟩
        exact ⟨j + 1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩
    rcases hlog N hpos with ⟨k, hk1, hk2⟩
    refine ⟨k, ?_, hk1, hk2⟩
    by_contra hlt
    have hpw : 2 ^ (k + 1) ≤ 2 ^ (q * (C + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
   rcases hk_ex with ⟨k, hkq, hklo, hkhi⟩
   have hexp : q * (C + k + 1) < p * N := by
    have h1 : q * (C + k + 1) < 2 ^ k := by
     have hsum : q * (C + k + 1) ≤ 2 * (q * k) := by
      have hC : C + k + 1 ≤ 2 * k := by
       have : 1 * (C + 2) ≤ q * (C + 2) := Nat.mul_le_mul_right _ hq; omega
      calc q * (C + k + 1) ≤ q * (2 * k) := Nat.mul_le_mul_left q hC
       _ = 2 * (q * k) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
     have hqk : 2 * (q * k) < 2 ^ k := by
      suffices hs : ∀ m ≥ q * (C + 2), 2 * (q * m) < 2 ^ m from hs k hkq
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
       set M := q * (C + 2)
       have hM4 : 4 ≤ M := by have : 1 * 4 ≤ q * (C + 2) := Nat.mul_le_mul hq (by omega); omega
       have hqM : 2 * (q * M) ≤ M * M := by
        have h2q : 2 * q ≤ M := by
         calc 2 * q = q * 2 := Nat.mul_comm 2 q
          _ ≤ q * (C + 2) := Nat.mul_le_mul_left q (by omega)
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right M h2q
       suffices hsq : ∀ s ≥ 5, s * s < 2 ^ s by
        have hM5 : 5 ≤ M := by have : 1 * 6 ≤ q * (C + 2) := Nat.mul_le_mul hq (by omega); omega
        exact lt_of_le_of_lt hqM (hsq M hM5)
       intro s hs
       induction s, hs using Nat.le_induction with
       | base =>
        have h5 : (2 : ℕ) ^ 5 = 32 := rfl
        omega
       | succ s hss ihs =>
        have hlin : (s + 1) * (s + 1) < 2 * (s * s) := by
         have h3s : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
         calc (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
               simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ < s * s + s * s := by omega
          _ = 2 * (s * s) := (Nat.two_mul _).symm
        have hp2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      | succ m hmm ihm =>
       have hm1 : 1 ≤ m := by have : 1 * 4 ≤ q * (C + 2) := Nat.mul_le_mul hq (by omega); omega
       have hq1 : 2 * q ≤ 2 * (q * m) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right q hm1)
       have hadd : 2 * (q * (m + 1)) = 2 * (q * m) + 2 * q := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
       have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
       omega
     exact lt_of_le_of_lt hsum hqk
    have h2 : 2 ^ k ≤ p * N := le_trans hklo (Nat.le_mul_of_pos_left N hp)
    exact lt_of_lt_of_le h1 h2
   calc (2 ^ r + 2 ^ (2 * r + 1) * (2 * r + N)) ^ q
    ≤ (2 ^ C * N) ^ q := Nat.pow_le_pow_left hbase q
    _ ≤ (2 ^ C * 2 ^ (k + 1)) ^ q := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (le_of_lt hkhi)) q
    _ = 2 ^ (q * (C + k + 1)) := by
     rw [← Nat.pow_add, ← Nat.pow_mul]; congr 1; simp [Nat.mul_add, Nat.add_assoc, Nat.mul_comm]
    _ < 2 ^ (p * N) := Nat.pow_lt_pow_right (by omega) hexp

/-- Exact characterization of the heteroclinic directed graph of `treeHomeo S`: `p ~> q` holds if
and only if `p = p_{sigma ++ [a]}` and `q = p_sigma` for some active child edge `sigma ++ [a] in
S`. -/
theorem treeHomeo_heteroclinic_iff (S : List ℕ → Bool) (p q : ℕ → Bool) :
    HasHeteroclinicOrbit (treeHomeo S) p q ↔
      ∃ (σ : List ℕ) (a : ℕ),
        S (σ ++ [a]) = true ∧ p = treeVertexPoint (σ ++ [a]) ∧ q = treeVertexPoint σ := by
 constructor
 · rintro ⟨hne, x, hneg, hpos⟩
   rcases poT S x with hfix | ⟨σ, a, t, z, ha, rfl⟩
   · have hxs : (treeHomeo S).symm x = x := (treeHomeo S).injective (by simp [hfix])
     have hf : ∀ n, ((treeHomeo S)^[n]) x = x := fun n => by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
     have hb : ∀ n, ((treeHomeo S).symm^[n]) x = x := fun n => by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hxs]
     have hf' : (fun n => ((treeHomeo S)^[n]) x) = fun _ => x := funext hf
     have hb' : (fun n => ((treeHomeo S).symm^[n]) x) = fun _ => x := funext hb
     rw [hf'] at hpos; rw [hb'] at hneg; exact absurd (tendsto_nhds_unique hneg hpos) hne
   · have hb' := funext (trHSI ha t z)
     have hf' := funext (trHIC ha t z)
     rw [hb'] at hneg; rw [hf'] at hpos
     exact ⟨σ, a, ha, tendsto_nhds_unique hneg (teCBN σ a t z),
      tendsto_nhds_unique hpos (teCBP σ a t z)⟩
 · rintro ⟨σ, a, ha, rfl, rfl⟩
   have hne : treeVertexPoint (σ ++ [a]) ≠ treeVertexPoint σ := fun h => by
    have := congrArg List.length (trVPI h); simp at this
   refine ⟨hne, prependBits (transitPrefix (chB σ a 0).1 (chB σ a 0).2) (fun _ => false), ?_, ?_⟩
   · simp only [trHSI ha 0]; exact teCBN σ a 0 _
   · simp only [trHIC ha 0]; exact teCBP σ a 0 _

private lemma heC {f₁ f₂ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool)}
 (hconj : ∀ x, φ (f₁ x) = f₂ (φ x)) {p q : ℕ → Bool} :
 HasHeteroclinicOrbit f₁ p q ↔ HasHeteroclinicOrbit f₂ (φ p) (φ q) := by
 have hit : ∀ n x, φ ((f₁^[n]) x) = (f₂^[n]) (φ x) := fun n => by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply', hconj, ih,
   Function.iterate_succ_apply']
 have hsymm : ∀ x, φ (f₁.symm x) = f₂.symm (φ x) := fun x =>
  f₂.injective (by rw [Homeomorph.apply_symm_apply, ← hconj, Homeomorph.apply_symm_apply])
 have hits : ∀ n x, φ ((f₁.symm^[n]) x) = (f₂.symm^[n]) (φ x) := fun n => by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply', hsymm, ih,
   Function.iterate_succ_apply']
 constructor
 · rintro ⟨hne, x, hneg, hpos⟩
   refine ⟨fun h => hne (φ.injective h), φ x, ?_, ?_⟩
   · have := (φ.continuous.tendsto p).comp hneg
     simpa only [Function.comp_def, hits] using this
   · have := (φ.continuous.tendsto q).comp hpos
     simpa only [Function.comp_def, hit] using this
 · rintro ⟨hne, y, hneg, hpos⟩
   refine ⟨fun h => hne (congrArg φ h), φ.symm y, ?_, ?_⟩
   · have := (φ.symm.continuous.tendsto (φ p)).comp hneg
     rw [Homeomorph.symm_apply_apply] at this
     refine this.congr fun n => ?_
     simp only [Function.comp_def]
     exact φ.injective (by rw [Homeomorph.apply_symm_apply, hits, Homeomorph.apply_symm_apply])
   · have := (φ.symm.continuous.tendsto (φ q)).comp hpos
     rw [Homeomorph.symm_apply_apply] at this
     refine this.congr fun n => ?_
     simp only [Function.comp_def]
     exact φ.injective (by rw [Homeomorph.apply_symm_apply, hit, Homeomorph.apply_symm_apply])
private lemma roTPC {S : List ℕ → Bool} (hS : IsRootedTree S) :
 ∀ {u v : List ℕ}, u <+: v → S v = true → S u = true := by
 rintro u _ ⟨w, rfl⟩
 induction w using List.reverseRecOn with
 | nil => simp
 | append_singleton w a ih =>
  intro h; rw [← List.append_assoc] at h; exact ih (hS.2 (u ++ w) a h)
private lemma isOTH {S₁ S₂ : List ℕ → Bool} (hS₁ : IsRootedTree S₁) (hS₂ : IsRootedTree S₂)
 (hconj : AreTopologicallyConjugate (treeHomeo S₁) (treeHomeo S₂)) :
 RootedTreesIso S₁ S₂ := by
 rcases hconj with ⟨φ, hφ⟩
 by_cases htriv₁ : ∀ u, S₁ u = true → u = []
 · have htriv₂ : ∀ v, S₂ v = true → v = [] := by
    intro v hv
    cases hrev : v.reverse with
    | nil => exact List.reverse_eq_nil_iff.mp hrev
    | cons a revSig =>
     have hv' : v = revSig.reverse ++ [a] := by
      rw [← List.reverse_reverse v, hrev, List.reverse_cons]
     have hhet : HasHeteroclinicOrbit (treeHomeo S₂)
      (treeVertexPoint (revSig.reverse ++ [a])) (treeVertexPoint revSig.reverse) :=
      (treeHomeo_heteroclinic_iff S₂ _ _).mpr ⟨revSig.reverse, a, hv' ▸ hv, rfl, rfl⟩
     have hpre : HasHeteroclinicOrbit (treeHomeo S₁)
      (φ.symm (treeVertexPoint (revSig.reverse ++ [a])))
      (φ.symm (treeVertexPoint revSig.reverse)) := by
      have := (heC hφ (p := φ.symm (treeVertexPoint (revSig.reverse ++ [a])))
       (q := φ.symm (treeVertexPoint revSig.reverse))).mpr
       (by simpa using hhet)
      exact this
     rcases (treeHomeo_heteroclinic_iff S₁ _ _).mp hpre with ⟨σ, b, hsb, _, _⟩
     have := htriv₁ (σ ++ [b]) hsb; simp at this
   refine ⟨id, rfl, ⟨fun u hu => ?_, Set.injOn_id _, fun v hv => ?_⟩, fun _ _ _ _ => Iff.rfl⟩
   · change S₂ u = true; rw [htriv₁ u hu]; exact hS₂.1
   · refine ⟨[], hS₁.1, (htriv₂ v hv).symm⟩
 · push Not at htriv₁
   rcases htriv₁ with ⟨u₀, hu₀, hne₀⟩
   have hex₁ : ∃ a₀, S₁ [a₀] = true := by
    cases u₀ with
    | nil => exact absurd rfl hne₀
    | cons a₀ rest => exact ⟨a₀, roTPC hS₁ ⟨rest, rfl⟩ hu₀⟩
   rcases hex₁ with ⟨a₀, ha₀⟩
   have hactive : ∀ (S : List ℕ → Bool), IsRootedTree S → (∃ c, S [c] = true) →
    ∀ p, (∃ q, HasHeteroclinicOrbit (treeHomeo S) p q ∨
     HasHeteroclinicOrbit (treeHomeo S) q p) ↔ ∃ u, S u = true ∧ p = treeVertexPoint u := by
    intro S hS ⟨c, hc⟩ p; constructor
    · rintro ⟨q, h | h⟩
      · rcases (treeHomeo_heteroclinic_iff S p q).mp h with ⟨σ, a, ha, rfl, _⟩
        exact ⟨σ ++ [a], ha, rfl⟩
      · rcases (treeHomeo_heteroclinic_iff S q p).mp h with ⟨σ, a, ha, _, rfl⟩
        exact ⟨σ, hS.2 σ a ha, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      cases hrev : u.reverse with
      | nil =>
       rw [List.reverse_eq_nil_iff.mp hrev]
       exact ⟨treeVertexPoint [c], Or.inr ((treeHomeo_heteroclinic_iff S _ _).mpr
        ⟨[], c, hc, rfl, rfl⟩)⟩
      | cons a revSig =>
       have hu' : u = revSig.reverse ++ [a] := by
        rw [← List.reverse_reverse u, hrev, List.reverse_cons]
       rw [hu']
       exact ⟨treeVertexPoint revSig.reverse, Or.inl ((treeHomeo_heteroclinic_iff S _ _).mpr
        ⟨revSig.reverse, a, hu' ▸ hu, rfl, rfl⟩)⟩
   have hex₂ : ∃ c₂, S₂ [c₂] = true := by
    have h1 : HasHeteroclinicOrbit (treeHomeo S₁) (treeVertexPoint [a₀]) (treeVertexPoint []) :=
     (treeHomeo_heteroclinic_iff S₁ _ _).mpr ⟨[], a₀, ha₀, rfl, rfl⟩
    rcases (treeHomeo_heteroclinic_iff S₂ _ _).mp ((heC hφ).mp h1) with
     ⟨σ, b, hsb, _, _⟩
    cases h : σ ++ [b] with
    | nil => simp at h
    | cons c₂ rest => exact ⟨c₂, roTPC hS₂ ⟨rest, rfl⟩ (by simpa [h] using hsb)⟩
   have himg : ∀ u, S₁ u = true → ∃ v, S₂ v = true ∧ φ (treeVertexPoint u) = treeVertexPoint v :=
    fun u hu => by
     rcases (hactive S₁ hS₁ ⟨a₀, ha₀⟩ (treeVertexPoint u)).mpr ⟨u, hu, rfl⟩ with ⟨q, h | h⟩
     · exact (hactive S₂ hS₂ hex₂ _).mp ⟨φ q, Or.inl ((heC hφ).mp h)⟩
     · exact (hactive S₂ hS₂ hex₂ _).mp ⟨φ q, Or.inr ((heC hφ).mp h)⟩
   have htot : ∀ u : List ℕ, ∃ v : List ℕ,
    S₁ u = true → S₂ v = true ∧ φ (treeVertexPoint u) = treeVertexPoint v := fun u => by
    by_cases hu : S₁ u = true
    · rcases himg u hu with ⟨v, hv, heq⟩; exact ⟨v, fun _ => ⟨hv, heq⟩⟩
    · exact ⟨[], fun h => absurd h hu⟩
   choose ψ hψ using htot
   have hedge : ∀ u a, S₁ (u ++ [a]) = true → ∃ b, ψ (u ++ [a]) = ψ u ++ [b] := fun u a hua => by
    have hu : S₁ u = true := hS₁.2 u a hua
    have h1 : HasHeteroclinicOrbit (treeHomeo S₁) (treeVertexPoint (u ++ [a]))
     (treeVertexPoint u) := (treeHomeo_heteroclinic_iff S₁ _ _).mpr ⟨u, a, hua, rfl, rfl⟩
    have h2 := (heC hφ).mp h1
    rw [(hψ (u ++ [a]) hua).2, (hψ u hu).2] at h2
    rcases (treeHomeo_heteroclinic_iff S₂ _ _).mp h2 with ⟨σ, b, _, hp, hq⟩
    rw [trVPI hp, ← trVPI hq]; exact ⟨b, rfl⟩
   have hroot : ψ [] = [] := by
    cases hrev : (ψ []).reverse with
    | nil => exact List.reverse_eq_nil_iff.mp hrev
    | cons b revSig =>
     have hv : ψ [] = revSig.reverse ++ [b] := by
      rw [← List.reverse_reverse (ψ []), hrev, List.reverse_cons]
     have h2 : HasHeteroclinicOrbit (treeHomeo S₂) (φ (treeVertexPoint []))
      (treeVertexPoint revSig.reverse) := by
      rw [(hψ [] hS₁.1).2, hv]
      exact (treeHomeo_heteroclinic_iff S₂ _ _).mpr
       ⟨revSig.reverse, b, hv ▸ (hψ [] hS₁.1).1, rfl, rfl⟩
     have h1 : HasHeteroclinicOrbit (treeHomeo S₁) (treeVertexPoint [])
      (φ.symm (treeVertexPoint revSig.reverse)) :=
      (heC hφ).mpr (by simpa using h2)
     rcases (treeHomeo_heteroclinic_iff S₁ _ _).mp h1 with ⟨σ, a, _, hp, _⟩
     have := trVPI hp; simp at this
   have hlen : ∀ u, S₁ u = true → (ψ u).length = u.length := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro _; simp [hroot]
    | append_singleton u a ih =>
     intro hua
     rcases hedge u a hua with ⟨b, hb⟩
     rw [hb, List.length_append, List.length_append, ih (hS₁.2 u a hua)]; rfl
   have hpref_fwd : ∀ u v, S₁ v = true → u <+: v → ψ u <+: ψ v := by
    rintro u _ hv ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
     rw [← List.append_assoc] at hv ⊢
     rcases hedge (u ++ w) a hv with ⟨b, hb⟩
     rw [hb]; exact (ih (hS₁.2 _ a hv)).trans (List.prefix_append _ _)
   have hbij : Set.BijOn ψ {u | S₁ u = true} {v | S₂ v = true} := by
    refine ⟨fun u hu => (hψ u hu).1, fun u₁ hu₁ u₂ hu₂ heq => ?_, fun v hv => ?_⟩
    · have := (hψ u₁ hu₁).2.trans ((congrArg treeVertexPoint heq).trans (hψ u₂ hu₂).2.symm)
      exact trVPI (φ.injective this)
    · rcases (hactive S₂ hS₂ hex₂ (treeVertexPoint v)).mpr ⟨v, hv, rfl⟩ with ⟨q, h | h⟩
      · have h1 : HasHeteroclinicOrbit (treeHomeo S₁) (φ.symm (treeVertexPoint v)) (φ.symm q) :=
         (heC hφ).mpr (by simpa using h)
        rcases (hactive S₁ hS₁ ⟨a₀, ha₀⟩ _).mp ⟨φ.symm q, Or.inl h1⟩ with ⟨u, hu, hpu⟩
        refine ⟨u, hu, trVPI ?_⟩
        rw [← (hψ u hu).2, ← hpu, Homeomorph.apply_symm_apply]
      · have h1 : HasHeteroclinicOrbit (treeHomeo S₁) (φ.symm q) (φ.symm (treeVertexPoint v)) :=
         (heC hφ).mpr (by simpa using h)
        rcases (hactive S₁ hS₁ ⟨a₀, ha₀⟩ _).mp ⟨φ.symm q, Or.inr h1⟩ with ⟨u, hu, hpu⟩
        refine ⟨u, hu, trVPI ?_⟩
        rw [← (hψ u hu).2, ← hpu, Homeomorph.apply_symm_apply]
   refine ⟨ψ, hroot, hbij, fun u hu v hv => ⟨hpref_fwd u v hv, fun hp => ?_⟩⟩
   have hpre_edge : ∀ w b, S₂ (w ++ [b]) = true →
    ∀ u', S₁ u' = true → ψ u' = w ++ [b] → ∃ u₀ a, u' = u₀ ++ [a] ∧ ψ u₀ = w := by
    intro w b hwb u' hu' heq
    cases hrev : u'.reverse with
    | nil =>
     rw [List.reverse_eq_nil_iff.mp hrev, hroot] at heq; simp at heq
    | cons a revSig =>
     have hu'' : u' = revSig.reverse ++ [a] := by
      rw [← List.reverse_reverse u', hrev, List.reverse_cons]
     rcases hedge revSig.reverse a (hu'' ▸ hu') with ⟨b', hb'⟩
     rw [hu'', hb'] at heq; exact ⟨revSig.reverse, a, hu'', List.append_inj_left' heq rfl⟩
   rcases hp with ⟨d, hd⟩
   induction d using List.reverseRecOn generalizing v with
   | nil =>
    rw [List.append_nil] at hd; rw [hbij.injOn hu hv hd]
   | append_singleton d b ih =>
    rw [← List.append_assoc] at hd
    have hvb : S₂ ((ψ u ++ d) ++ [b]) = true := hd ▸ (hψ v hv).1
    rcases hpre_edge (ψ u ++ d) b hvb v hv hd.symm with ⟨v₀, a, rfl, hv₀⟩
    exact (ih v₀ (hS₁.2 v₀ a hv) hv₀.symm).trans (List.prefix_append _ _)
private lemma exINE {A : Set ℕ} (hA : A.Infinite) : Nonempty (ℕ ≃ A) := by
 let wf := Nat.lt_wfRel.wf
 let step : ℕ → A := fun n => Nat.rec ⟨wf.min A hA.nonempty, wf.min_mem A hA.nonempty⟩
  (fun _ prev =>
   let S : Set ℕ := {m | m ∈ A ∧ prev.1 < m}
   let hex : S.Nonempty := hA.exists_gt prev.1
   ⟨wf.min S hex, (wf.min_mem S hex).1⟩) n
 have hstep_lt : ∀ n, (step n).1 < (step (n + 1)).1 := fun n =>
  (wf.min_mem {m | m ∈ A ∧ (step n).1 < m} (hA.exists_gt (step n).1)).2
 have hmono : StrictMono (fun n => (step n).1) := strictMono_nat_of_lt_succ hstep_lt
 have hinj : Function.Injective step := fun a b h => hmono.injective (congrArg Subtype.val h)
 have hsurj : Function.Surjective step := fun ⟨x, hx⟩ => by
  have hge : ({n | x ≤ (step n).1} : Set ℕ).Nonempty := ⟨x, le_trans (hmono.id_le x) le_rfl⟩
  let m := wf.min {n | x ≤ (step n).1} hge
  have hm : x ≤ (step m).1 := wf.min_mem {n | x ≤ (step n).1} hge
  refine ⟨m, Subtype.ext ?_⟩
  rcases Nat.eq_or_lt_of_le hm with heq | hlt
  · exact heq.symm
  · cases hm0 : m with
    | zero =>
     rw [hm0] at hlt; exact absurd hlt (wf.not_lt_min A hx)
    | succ k =>
     have hkx : (step k).1 < x := lt_of_not_ge fun hle =>
      wf.not_lt_min {n | x ≤ (step n).1} hle (show k < m by omega)
     have hmin : (step (k + 1)).1 ≤ x :=
      not_lt.mp (wf.not_lt_min {r | r ∈ A ∧ (step k).1 < r} ⟨hx, hkx⟩)
     rw [hm0] at hlt; omega
 exact ⟨Equiv.ofBijective step ⟨hinj, hsurj⟩⟩
private def phSB (γInv : List ℕ → ℕ → ℕ) (τ : List ℕ) (rem : ℕ) : ℕ :=
 let aBnd := ((List.range (rem + 1)).map (γInv τ)).foldl max 0 + 1
 let kBnd := max aBnd (rem + 1)
 max (2 * aBnd) (4 * (kBnd + 1) * (kBnd + 1) + 4)
private def phMI (γ : List ℕ → ℕ → ℕ) (τ : List ℕ) (j : ℕ) : ℕ :=
  if Nat.beq (j % 2) 1 then j else 2 * Nat.pair (γ τ (j / 2).unpair.1) (j / 2).unpair.2
private def phEA (γ γInv : List ℕ → ℕ → ℕ) (x : ℕ → Bool) : ℕ → ℕ → List ℕ → ℕ → Bool
 | 0, _, _, _ => false
 | fuel + 1, pos, τ, rem =>
  let bnd := phSB γInv τ rem
  match (List.range (bnd + 1)).find? (fun r => x (pos + r)) with
  | none => false
  | some r =>
   if Nat.beq (r % 2) 0 then
    let a := r / 2
    let b := γ τ a
    if Nat.blt rem (2 * b) then false
    else if Nat.beq rem (2 * b) then true
    else phEA γ γInv x fuel (pos + r + 1) (τ ++ [a]) (rem - (2 * b + 1))
   else
    prependBits (List.replicate (2 * phMI γ τ (r / 2) + 1) false ++ [true])
     (fun i => x (pos + r + 1 + i)) rem
private def phiEval (α : List ℕ → ℕ ≃ ℕ) (x : ℕ → Bool) (k : ℕ) : Bool :=
  phEA (fun τ a => α τ a) (fun τ b => (α τ).symm b) x (k + 1) 0 [] k
private lemma phSBE (α : List ℕ → ℕ ≃ ℕ) (τ : List ℕ) (rem a : ℕ)
 (hgt : phSB (fun σ b => (α σ).symm b) τ rem < 2 * a) :
 rem < 2 * α τ a := by
 unfold phSB at hgt
 set aBnd := ((List.range (rem + 1)).map fun b => (α τ).symm b).foldl max 0 + 1
 have h2a : 2 * aBnd < 2 * a := lt_of_le_of_lt (le_max_left _ _) hgt
 have ha : aBnd ≤ a := by omega
 have hfold_ge : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → x ≤ l.foldl max init := by
  intro l; induction l with
  | nil => intros _ _ h; cases h
  | cons c cs ih =>
   intro init x hx
   rcases List.mem_cons.mp hx with rfl | hm
   · have hinit : ∀ (ys : List ℕ) (m : ℕ), m ≤ ys.foldl max m := fun ys => by
      induction ys with
      | nil => intro _; exact le_rfl
      | cons d ds ihd => intro m; exact le_trans (le_max_left m d) (ihd _)
     exact le_trans (le_max_right init x) (hinit cs _)
   · exact ih _ x hm
 have hbig : rem < α τ a := by
  by_contra hle
  have hmem : (α τ).symm (α τ a) ∈ (List.range (rem + 1)).map (fun b => (α τ).symm b) :=
   List.mem_map.mpr ⟨α τ a, List.mem_range.mpr (by omega), rfl⟩
  have := hfold_ge _ 0 _ hmem
  rw [Equiv.symm_apply_apply] at this; omega
 omega
private lemma phSBO (α : List ℕ → ℕ ≃ ℕ) (τ : List ℕ) (rem j : ℕ)
 (hgt : phSB (fun σ b => (α σ).symm b) τ rem < 2 * j + 1) :
 rem < 2 * phMI (fun σ a => α σ a) τ j + 1 := by
 have h4 : 4 * (max (((List.range (rem + 1)).map fun b => (α τ).symm b).foldl max 0 + 1)
  (rem + 1) + 1) * (max (((List.range (rem + 1)).map fun b => (α τ).symm b).foldl max 0 + 1)
  (rem + 1) + 1) + 4 < 2 * j + 1 := lt_of_le_of_lt (le_max_right _ _) hgt
 set aBnd := ((List.range (rem + 1)).map fun b => (α τ).symm b).foldl max 0 + 1
 set kBnd := max aBnd (rem + 1)
 unfold phMI
 cases hodd : Nat.beq (j % 2) 1
 · have hpair : (kBnd + 1) * (kBnd + 1) < j / 2 := by
    have hmul : 4 * (kBnd + 1) * (kBnd + 1) = 4 * ((kBnd + 1) * (kBnd + 1)) := Nat.mul_assoc _ _ _
    omega
   have hsq := naPLS (j / 2).unpair.1 (j / 2).unpair.2
   rw [Nat.pair_unpair] at hsq
   have hmax : kBnd + 1 ≤ max (j / 2).unpair.1 (j / 2).unpair.2 := by
    by_contra hn
    have hle : max (j / 2).unpair.1 (j / 2).unpair.2 + 1 ≤ kBnd + 1 := by omega
    have := Nat.mul_le_mul hle hle; omega
   rcases le_max_iff.mp hmax with ha | hidx
   · have ha' : 2 * aBnd < 2 * (j / 2).unpair.1 := by have : aBnd ≤ kBnd := le_max_left _ _; omega
     have hgt_a : rem < 2 * α τ (j / 2).unpair.1 := by
      have h1 : aBnd < (j / 2).unpair.1 := by omega
      have h2 : phSB (fun σ b => (α σ).symm b) τ rem <
       2 * (phSB (fun σ b => (α σ).symm b) τ rem + 1) := by omega
      have hfold_ge : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → x ≤ l.foldl max init := by
       intro l; induction l with
       | nil => intros _ _ h; cases h
       | cons c cs ih =>
        intro init x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · have hinit : ∀ (ys : List ℕ) (m : ℕ), m ≤ ys.foldl max m := fun ys => by
           induction ys with
           | nil => intro _; exact le_rfl
           | cons d ds ihd => intro m; exact le_trans (le_max_left m d) (ihd _)
          exact le_trans (le_max_right init x) (hinit cs _)
        · exact ih _ x hm
      by_contra hle
      have hmem : (α τ).symm (α τ (j / 2).unpair.1) ∈
       (List.range (rem + 1)).map (fun b => (α τ).symm b) :=
       List.mem_map.mpr ⟨α τ (j / 2).unpair.1, List.mem_range.mpr (by omega), rfl⟩
      have := hfold_ge _ 0 _ hmem
      rw [Equiv.symm_apply_apply] at this; omega
     have hpl := Nat.left_le_pair (α τ (j / 2).unpair.1) (j / 2).unpair.2
     simp only [Bool.false_eq_true, ↓reduceIte]; omega
   · have hr : rem + 1 ≤ kBnd := le_max_right _ _
     have hpr := Nat.right_le_pair (α τ (j / 2).unpair.1) (j / 2).unpair.2
     simp only [Bool.false_eq_true, ↓reduceIte]; omega
 · have hr : rem + 1 ≤ kBnd := le_max_right _ _
   have hmul : 4 * (kBnd + 1) * (kBnd + 1) = 4 * ((kBnd + 1) * (kBnd + 1)) := Nat.mul_assoc _ _ _
   have h2 : kBnd + 1 ≤ (kBnd + 1) * (kBnd + 1) := Nat.le_mul_of_pos_right _ (by omega)
   simp only [↓reduceIte]; omega
private lemma phEAS (α : List ℕ → ℕ ≃ ℕ) (w : List Bool) (y : ℕ → Bool) : ∀ fuel pos τ rem,
  phEA (fun σ a => α σ a) (fun σ b => (α σ).symm b) (prependBits w y) fuel (pos + w.length) τ rem =
  phEA (fun σ a => α σ a) (fun σ b => (α σ).symm b) y fuel pos τ rem := by
 intro fuel
 induction fuel with
 | zero => intros; rfl
 | succ fuel ih =>
  intro pos τ rem
  have hshift : ∀ m, prependBits w y (pos + w.length + m) = y (pos + m) := fun m => by
   have hge : w.length ≤ pos + w.length + m := by omega
   simp only [prependBits, List.getElem?_eq_none hge]; congr 1; omega
  simp only [phEA, hshift]
  cases (List.range (phSB (fun σ b => (α σ).symm b) τ rem + 1)).find?
   (fun r => y (pos + r)) with
  | none => rfl
  | some r =>
   cases hre : Nat.beq (r % 2) 0
   · simp only [hre, Bool.false_eq_true, ↓reduceIte, prependBits]
     cases (List.replicate (2 * phMI (fun σ a => α σ a) τ (r / 2) + 1) false ++
      [true])[rem]? with
     | some _ => rfl
     | none =>
      have := hshift (r + 1 + (rem -
       (List.replicate (2 * phMI (fun σ a => α σ a) τ (r / 2) + 1) false ++ [true]).length))
      unfold prependBits at this; simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
   · simp only [hre, ↓reduceIte]
     split_ifs
     · rfl
     · rfl
     · have := ih (pos + r + 1) (τ ++ [r / 2]) (rem - (2 * α τ (r / 2) + 1))
       simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
private lemma phEAE (α : List ℕ → ℕ ≃ ℕ) (a : ℕ) (y : ℕ → Bool)
 (fuel : ℕ) (τ : List ℕ) (rem : ℕ) (hfuel : rem < fuel + 1) :
 phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b)
  (prependBits (List.replicate (2 * a) false ++ [true]) y) (fuel + 1) 0 τ rem =
 prependBits (List.replicate (2 * α τ a) false ++ [true])
  (fun m => phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b)
   y fuel 0 (τ ++ [a]) m) rem := by
 set bnd := phSB (fun σ b => (α σ).symm b) τ rem
 have hval : ∀ r, prependBits (List.replicate (2 * a) false ++ [true]) y r =
  if r < 2 * a then false else if r = 2 * a then true else y (r - (2 * a + 1)) := fun r => by
  by_cases h1 : r < 2 * a
  · simp [prependBits, List.getElem?_append, h1]
  · by_cases h2 : r = 2 * a
    · subst h2; simp [prependBits]
    · have hge : (List.replicate (2 * a) false ++ [true]).length ≤ r := by simp; omega
      simp [prependBits, h1, h2, List.getElem?_eq_none hge]
 by_cases hle : 2 * a ≤ bnd
 · have hfind : (List.range (bnd + 1)).find?
    (fun r => prependBits (List.replicate (2 * a) false ++ [true]) y (0 + r)) =
    some (2 * a) := by
    rw [List.find?_eq_some_iff_append]
    have hsp : List.range (bnd + 1) =
     List.range (2 * a) ++ (2 * a :: (List.range (bnd - 2 * a)).map (· + (2 * a + 1))) := by
     refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
     simp only [List.getElem_range]
     by_cases hia : i < 2 * a
     · rw [List.getElem_append_left (by simp [hia]), List.getElem_range]
     · rw [List.getElem_append_right (by simp; omega)]
       by_cases heq : i = 2 * a
       · subst heq; simp
       · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - 2 * a ≠ 0 by omega)
         simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]; omega
    exact ⟨by simp [hval], List.range (2 * a),
     (List.range (bnd - 2 * a)).map (· + (2 * a + 1)), hsp, fun r hr => by
      simp [hval, List.mem_range.mp hr]⟩
   dsimp only [phEA]; rw [hfind]
   simp only [show (2 * a) % 2 = 0 by omega, Nat.beq_refl, ↓reduceIte,
    show 2 * a / 2 = a by omega, zero_add]
   by_cases h1 : rem < 2 * α τ a
   · simp [(naBET1 _ _).mpr h1, prependBits,
       List.getElem?_append_left (show rem < (List.replicate (2 * α τ a) false).length by simp
         [h1]), h1]
   · have hnb : Nat.blt rem (2 * α τ a) = false := by
      cases hc : Nat.blt rem (2 * α τ a); · rfl
      exact absurd ((naBET1 _ _).mp hc) h1
     by_cases h2 : rem = 2 * α τ a
     · subst h2; simp [hnb, prependBits]
     · have hne : Nat.beq rem (2 * α τ a) = false := by
        cases hc : Nat.beq rem (2 * α τ a); · rfl
        exact absurd ((naBET _ _).mp hc) h2
       have hge : (List.replicate (2 * α τ a) false ++ [true]).length ≤ rem := by simp; omega
       simp only [hnb, hne, Bool.false_eq_true, ↓reduceIte, prependBits,
        List.getElem?_eq_none hge, List.length_append, List.length_replicate,
        List.length_singleton]
       have hlen : (List.replicate (2 * a) false ++ [true]).length = 2 * a + 1 := by simp
       have hsh := phEAS α (List.replicate (2 * a) false ++ [true]) y
        fuel 0 (τ ++ [a]) (rem - (2 * α τ a + 1))
       simpa [hlen] using hsh
 · have hfind : (List.range (bnd + 1)).find?
    (fun r => prependBits (List.replicate (2 * a) false ++ [true]) y (0 + r)) =
    none := by
    rw [List.find?_eq_none]; intro r hr
    simp [hval, show r < 2 * a by have := List.mem_range.mp hr; omega]
   have hrem : rem < 2 * α τ a := phSBE α τ rem a (by omega)
   unfold phEA; dsimp only; rw [hfind]
   have hlt1 : rem < (List.replicate (2 * α τ a) false).length := by simp [hrem]
   have hlt2 : rem < (List.replicate (2 * α τ a) false ++ [true]).length := by simp; omega
   simp [prependBits, List.getElem?_append_left hlt1, hrem]
private def apAS (α : List ℕ → ℕ ≃ ℕ) (τ : List ℕ) : List ℕ :=
  (List.range τ.length).foldl (fun acc i => acc ++ [α (τ.take i) ((τ[i]?).getD 0)]) []
private lemma phECW (α : List ℕ → ℕ ≃ ℕ) (u : List ℕ) (y : ℕ → Bool) : ∀ fuel τ rem, rem < fuel →
  phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b) (prependBits (treeCodeWord u) y) fuel 0 τ rem =
  prependBits (treeCodeWord ((List.range u.length).foldl
   (fun acc i => acc ++ [α (τ ++ u.take i) ((u[i]?).getD 0)]) []))
   (fun m => phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b)
    y (fuel - u.length) 0 (τ ++ u) m) rem := by
 induction u with
 | nil =>
  intro fuel τ rem _
  simp only [treeCodeWord, List.length_nil, Nat.sub_zero, List.append_nil]; rfl
 | cons a u ih =>
  intro fuel τ rem hrem
  cases fuel with
  | zero => omega
  | succ fuel =>
   have hrew : prependBits (treeCodeWord (a :: u)) y =
    prependBits (List.replicate (2 * a) false ++ [true])
     (prependBits (treeCodeWord u) y) := by
    simp [treeCodeWord, ← prBA, List.append_assoc]
   rw [hrew, phEAE α a _ fuel τ rem hrem]
   have hfl : (List.range (a :: u).length).foldl
    (fun acc i => acc ++ [α (τ ++ (a :: u).take i) (((a :: u)[i]?).getD 0)]) [] =
    α τ a :: (List.range u.length).foldl
     (fun acc i => acc ++ [α ((τ ++ [a]) ++ u.take i) ((u[i]?).getD 0)]) [] := by
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [List.take_zero, List.append_nil, List.getElem?_cons_zero, Option.getD_some,
     List.nil_append, List.take_succ_cons, List.getElem?_cons_succ]
    have hinit : ∀ (l : List ℕ) (f : ℕ → ℕ) (x₀ : ℕ) (xs : List ℕ),
     l.foldl (fun acc i => acc ++ [f i]) (x₀ :: xs) =
      x₀ :: l.foldl (fun acc i => acc ++ [f i]) xs := fun l f => by
     induction l with
     | nil => intros; rfl
     | cons c cs ihc => intros x₀ xs; simp [ihc]
    rw [hinit]
    congr 1; exact liFC (fun acc i _ => by simp only [List.append_assoc, List.singleton_append]) []
   rw [hfl]
   simp only [treeCodeWord, show List.replicate (2 * α τ a) false ++
      (true :: treeCodeWord ((List.range u.length).foldl (fun acc i =>
        acc ++ [α ((τ ++ [a]) ++
          u.take i) ((u[i]?).getD 0)]) [])) = (List.replicate (2 * α τ a) false ++ [true]) ++
            treeCodeWord ((List.range u.length).foldl (fun acc i =>
              acc ++ [α ((τ ++ [a]) ++ u.take i) ((u[i]?).getD 0)]) []) by simp,
    prBA, List.length_cons, Nat.succ_sub_succ_eq_sub]
   by_cases hle : rem < 2 * α τ a + 1
   · simp only [← prBA]
     conv_rhs => rw [← List.append_assoc]
     have hlt1 : rem < (List.replicate (2 * α τ a) false ++ [true]).length := by simp; omega
     have hlt2 : rem < ((List.replicate (2 * α τ a) false ++ [true]) ++
      treeCodeWord ((List.range u.length).foldl
       (fun acc i => acc ++ [α ((τ ++ [a]) ++ u.take i) ((u[i]?).getD 0)]) [])).length :=
      by simp; omega
     unfold prependBits
     rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
      List.getElem_append_left hlt1]
   · have hge1 : (List.replicate (2 * α τ a) false).length ≤ rem := by simp; omega
     obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show rem - 2 * α τ a ≠ 0 by omega)
     have hih := ih fuel (τ ++ [a]) d (by omega)
     have hassoc : ∀ (i : ℕ), (τ ++ [a]) ++ u.take i = τ ++ (a :: u.take i) := fun _ => by simp
     have hassoc2 : (τ ++ [a]) ++ u = τ ++ (a :: u) := by simp
     unfold prependBits at hih ⊢
     simp only [List.getElem?_eq_none hge1, List.length_replicate, hd,
      List.getElem?_cons_succ, List.getElem?_nil,
      List.length_cons, Nat.succ_sub_succ_eq_sub, hassoc, hassoc2] at hih ⊢
     exact hih
private lemma phET (α : List ℕ → ℕ ≃ ℕ) (τ : List ℕ) (j : ℕ) (z : ℕ → Bool) :
 phiEval α (prependBits (transitPrefix τ j) z) =
  prependBits (transitPrefix (apAS α τ) (phMI (fun σ a => α σ a) τ j)) z := by
 funext k; unfold phiEval
 have hrew : prependBits (transitPrefix τ j) z =
  prependBits (treeCodeWord τ) (prependBits (List.replicate (2 * j + 1) false ++ [true]) z) :=
  by simp [transitPrefix, prBA, List.append_assoc]
 have hseq : (List.range τ.length).foldl
  (fun acc i => acc ++ [α ([] ++ τ.take i) ((τ[i]?).getD 0)]) [] = apAS α τ := by
  cases τ <;> simp [apAS]
 rw [hrew, phECW α τ _ (k + 1) [] k (Nat.lt_succ_self k), hseq, List.nil_append]
 have hcw_ge : ∀ u : List ℕ, u.length ≤ (treeCodeWord u).length := fun u => by
  induction u with
  | nil => rfl
  | cons b u ih => simp [treeCodeWord]; omega
 have hlen_eq : (apAS α τ).length = τ.length := by
  cases τ with
  | nil => rfl
  | cons a as =>
   have hfl : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : List ℕ),
    (l.foldl (fun acc i => acc ++ [f i]) init).length = init.length + l.length := by
    intro l f; induction l with
    | nil => simp
    | cons c cs ih => intro init; rw [List.foldl_cons, ih]; simp; omega
   simpa [apAS] using hfl (List.range (as.length + 1)) (fun i =>
     α ((a :: as).take i) (((a :: as)[i]?).getD 0)) []
 simp only [transitPrefix, prBA]
 by_cases hkw : k < (treeCodeWord (apAS α τ)).length
 · simp [prependBits, List.getElem?_eq_getElem hkw]
 · have hge := Nat.le_of_not_lt hkw
   have hτk : τ.length ≤ k := le_trans (hlen_eq ▸ hcw_ge _) hge
   simp only [prependBits, List.getElem?_eq_none hge]
   set rem := k - (treeCodeWord (apAS α τ)).length
   obtain ⟨f, hf⟩ : ∃ f, k + 1 - τ.length = f + 1 := ⟨k - τ.length, by omega⟩
   rw [hf]
   set bnd := phSB (fun σ b => (α σ).symm b) τ rem
   have hval : ∀ r, prependBits (List.replicate (2 * j + 1) false ++ [true]) z r =
    if r < 2 * j + 1 then false else if r = 2 * j + 1 then true else z (r - (2 * j + 2)) :=
    fun r => by
     by_cases h1 : r < 2 * j + 1
     · simp [prependBits, List.getElem?_append, h1]
     · by_cases h2 : r = 2 * j + 1
       · subst h2; simp [prependBits]
       · have hge2 : (List.replicate (2 * j + 1) false ++ [true]).length ≤ r := by simp; omega
         simp [prependBits, h1, h2, List.getElem?_eq_none hge2]
   by_cases hle : 2 * j + 1 ≤ bnd
   · have hfind : (List.range (bnd + 1)).find?
      (fun r => prependBits (List.replicate (2 * j + 1) false ++ [true]) z (0 + r)) =
      some (2 * j + 1) := by
      rw [List.find?_eq_some_iff_append]
      have hsp : List.range (bnd + 1) = List.range (2 * j + 1) ++
       ((2 * j + 1) :: (List.range (bnd - (2 * j + 1))).map (· + (2 * j + 2))) := by
       refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
       simp only [List.getElem_range]
       by_cases hij : i < 2 * j + 1
       · rw [List.getElem_append_left (by simp [hij]), List.getElem_range]
       · rw [List.getElem_append_right (by simp; omega)]
         by_cases heq : i = 2 * j + 1
         · subst heq; simp
         · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show i - (2 * j + 1) ≠ 0 by omega)
           simp only [List.length_range, hm, List.getElem_cons_succ, List.getElem_map,
            List.getElem_range]; omega
      exact ⟨by simp [hval], _, _, hsp, fun r hr => by simp [hval, List.mem_range.mp hr]⟩
     have htail : (fun i => prependBits (List.replicate (2 * j + 1) false ++ [true]) z
      (2 * j + 1 + 1 + i)) = z := funext fun i => by
      rw [hval]; simp [show ¬(2 * j + 1 + 1 + i < 2 * j + 1) by omega,
       show 2 * j + 1 + 1 + i ≠ 2 * j + 1 by omega]
     have hfind' : (List.range (phSB (fun σ b => (α σ).symm b) τ rem + 1)).find?
      (fun r => prependBits (List.replicate (2 * j + 1) false) (prependBits [true] z) r) =
      some (2 * j + 1) := by simpa [prBA, zero_add] using hfind
     unfold phEA; dsimp only; simp only [zero_add]; rw [hfind']; dsimp only
     have hodd1 : Nat.beq ((2 * j + 1) % 2) 0 = false := by
      have : (2 * j + 1) % 2 = 1 := by omega
      rw [this]; rfl
     have hdiv1 : (2 * j + 1) / 2 = j := by omega
     simp only [hodd1, Bool.false_eq_true, ↓reduceIte, hdiv1, prBA] at htail ⊢
     rw [htail]; rfl
   · have hfind : (List.range (bnd + 1)).find?
      (fun r => prependBits (List.replicate (2 * j + 1) false ++ [true]) z (0 + r)) =
      none := by
      rw [List.find?_eq_none]; intro r hr
      simp [hval, show r < 2 * j + 1 by have := List.mem_range.mp hr; omega]
     have hrem : rem < 2 * phMI (fun σ a => α σ a) τ j + 1 := phSBO α τ rem j (by omega)
     simp only [prBA] at hfind; unfold phEA; dsimp only; rw [hfind]
     have hlt1 : rem < (List.replicate (2 * phMI (fun σ c => α σ c) τ j + 1) false).length :=
      by simp [hrem]
     rw [List.getElem?_replicate, if_pos hrem]
private lemma phEV (α : List ℕ → ℕ ≃ ℕ) (τ : List ℕ) :
 phiEval α (treeVertexPoint τ) = treeVertexPoint (apAS α τ) := by
 funext k; unfold phiEval treeVertexPoint
 have hseq : (List.range τ.length).foldl
  (fun acc i => acc ++ [α ([] ++ τ.take i) ((τ[i]?).getD 0)]) [] = apAS α τ := by
  cases τ <;> simp [apAS]
 rw [phECW α τ _ (k + 1) [] k (Nat.lt_succ_self k), hseq, List.nil_append]
 have hzero : ∀ f m, phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b)
  (fun _ => false) f 0 τ m = false := fun f m => by
  cases f with
  | zero => rfl
  | succ f' =>
   have hfn : (List.range (phSB (fun σ b => (α σ).symm b) τ m + 1)).find?
    (fun _ => false) = none := List.find?_eq_none.mpr (by simp)
   simp [phEA, hfn]
 simp only [hzero]
private lemma phEIP (α : List ℕ → ℕ ≃ ℕ) (u : List ℕ) (y : ℕ → Bool) (k : ℕ) (hk : k < u.length) :
 phiEval α (prependBits (treeCodeWord u) y) k =
  treeVertexPoint (apAS α u) k := by
 unfold phiEval treeVertexPoint
 have hseq : (List.range u.length).foldl
  (fun acc i => acc ++ [α ([] ++ u.take i) ((u[i]?).getD 0)]) [] = apAS α u := by
  cases u <;> simp [apAS]
 have hcw_ge : ∀ v : List ℕ, v.length ≤ (treeCodeWord v).length := fun v => by
  induction v with
  | nil => rfl
  | cons b v ih => simp [treeCodeWord]; omega
 have hlen_eq : (apAS α u).length = u.length := by
  cases u with
  | nil => rfl
  | cons a as =>
   have hfl : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : List ℕ),
    (l.foldl (fun acc i => acc ++ [f i]) init).length = init.length + l.length := by
    intro l f; induction l with
    | nil => simp
    | cons c cs ih => intro init; rw [List.foldl_cons, ih]; simp; omega
   simpa [apAS] using hfl (List.range (as.length + 1)) (fun i =>
     α ((a :: as).take i) (((a :: as)[i]?).getD 0)) []
 have hlt : k < (treeCodeWord (apAS α u)).length := lt_of_lt_of_le hk (hlen_eq ▸ hcw_ge _)
 rw [phECW α u y (k + 1) [] k (Nat.lt_succ_self k), hseq]
 simp [prependBits, List.getElem?_eq_getElem hlt]
private lemma coPE (α : List ℕ → ℕ ≃ ℕ) : Continuous (phiEval α) := by
 have hloc : ∀ fuel pos τ rem (x : ℕ → Bool), ∃ L : ℕ, ∀ y : ℕ → Bool, (∀ i < L, y i = x i) →
  phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b) y fuel pos τ rem =
  phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b) x fuel pos τ rem := by
  intro fuel
  induction fuel with
  | zero => intros; exact ⟨0, fun _ _ => rfl⟩
  | succ fuel ih =>
   intro pos τ rem x
   let bnd := phSB (fun σ b => (α σ).symm b) τ rem
   have hfind_eq : ∀ {L : ℕ} {y : ℕ → Bool}, pos + bnd + 1 ≤ L → (∀ i < L, y i = x i) →
    (List.range (bnd + 1)).find? (fun r => y (pos + r)) =
    (List.range (bnd + 1)).find? (fun r => x (pos + r)) := fun {L y} hL hy => by
    have : ∀ r ∈ List.range (bnd + 1), y (pos + r) = x (pos + r) := fun r hr =>
     hy (pos + r) (by have := List.mem_range.mp hr; omega)
    have hfl : ∀ l : List ℕ, (∀ r ∈ l, y (pos + r) = x (pos + r)) →
     l.find? (fun r => y (pos + r)) = l.find? (fun r => x (pos + r)) := fun l => by
     induction l with
     | nil => intro _; rfl
     | cons r rs ihr =>
      intro hl; simp only [List.find?_cons, hl r List.mem_cons_self]
      cases x (pos + r)
      · exact ihr fun s hs => hl s (List.mem_cons_of_mem r hs)
      · rfl
    exact hfl _ this
   cases hfx : (List.range (bnd + 1)).find? (fun r => x (pos + r)) with
   | none =>
    refine ⟨pos + bnd + 1, fun y hy => ?_⟩
    dsimp only [phEA]; rw [hfind_eq le_rfl hy, hfx]
   | some r =>
    have hrb : r ≤ bnd := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some hfx))
    rcases ih (pos + r + 1) (τ ++ [r / 2]) (rem - (2 * α τ (r / 2) + 1)) x with ⟨L₁, hL₁⟩
    let L := max (pos + bnd + rem + 2) L₁
    refine ⟨L, fun y hy => ?_⟩
    have hL0 : pos + bnd + 1 ≤ L := le_trans (by omega) (le_max_left _ _)
    unfold phEA; dsimp only; rw [hfind_eq hL0 hy, hfx]; dsimp only
    cases hre : Nat.beq (r % 2) 0
    · simp only [Bool.false_eq_true, ↓reduceIte, prependBits]
      cases (List.replicate (2 * phMI (fun σ c => α σ c) τ (r / 2) + 1) false ++
       [true])[rem]? with
      | some b => rfl
      | none =>
       refine hy _ (lt_of_lt_of_le ?_ (le_max_left _ _)); omega
    · simp only [↓reduceIte]
      split_ifs
      · rfl
      · rfl
      · exact hL₁ y fun i hi => hy i (lt_of_lt_of_le hi (le_max_right _ _))
 refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun x => ?_
 rcases hloc (k + 1) 0 [] k x with ⟨L, hL⟩
 rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
 exact Filter.mem_of_superset ((isOC x L).mem_nhds fun _ _ => rfl) (fun y hy => hL y hy)
private def phIS (α : List ℕ → ℕ ≃ ℕ) (q : List Bool × (ℕ × (List ℕ × ℕ))) :
 Option Bool ⊕ (ℕ × (List ℕ × ℕ)) :=
 let pref := q.1
 let pos := q.2.1
 let τ := q.2.2.1
 let rem := q.2.2.2
 let bnd := phSB (fun σ b => (α σ).symm b) τ rem
 if Nat.blt pref.length (pos + bnd + rem + 2) then Sum.inl none
 else
  match (List.range (bnd + 1)).find? (fun r => (pref[pos + r]?).getD false) with
  | none => Sum.inl (some false)
  | some r =>
   if Nat.beq (r % 2) 0 then
    let a := r / 2
    let b := α τ a
    if Nat.blt rem (2 * b) then Sum.inl (some false)
    else if Nat.beq rem (2 * b) then Sum.inl (some true)
    else Sum.inr (pos + r + 1, (τ ++ [a], rem - (2 * b + 1)))
   else
    let j' := phMI (fun σ c => α σ c) τ (r / 2)
    if Nat.blt rem (2 * j' + 1) then Sum.inl (some false)
    else if Nat.beq rem (2 * j' + 1) then Sum.inl (some true)
    else Sum.inl (some ((pref[pos + r + 1 + (rem - (2 * j' + 2))]?).getD false))
private lemma coPIS (α : List ℕ → ℕ ≃ ℕ) (hαF : Computable₂ (fun τ a => α τ a))
 (hBnd : Computable₂ (phSB (fun σ b => (α σ).symm b)))
 (hfindC : ∀ {β' : Type} [Primcodable β'] {fl : β' → List ℕ} {fp : β' → ℕ → Bool},
  Computable fl → Computable₂ fp → Computable (fun z => (fl z).find? (fp z))) :
 Computable (phIS α) := by
 let Q := List Bool × (ℕ × (List ℕ × ℕ))
 have hpr : Computable (fun q : Q => q.1) := Computable.fst
 have hpos : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
 have hτ : Computable (fun q : Q => q.2.2.1) :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
 have hrem : Computable (fun q : Q => q.2.2.2) :=
  Computable.snd.comp (Computable.snd.comp Computable.snd)
 have hbnd := hBnd.comp hτ hrem
 have hlim := Primrec.nat_add.to_comp.comp
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hpos hbnd) hrem)
  (Computable.const 2)
 have hfn := hfindC (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hbnd))
  (Computable.option_getD (Primrec.list_getElem?.to_comp.comp (hpr.comp Computable.fst)
    (Primrec.nat_add.to_comp.comp (hpos.comp Computable.fst) Computable.snd))
   (Computable.const false)).to₂
 have hinl : ∀ {g : Q × ℕ → Option Bool}, Computable g →
  Computable (fun s : Q × ℕ => (Sum.inl (g s) : Option Bool ⊕ (ℕ × (List ℕ × ℕ)))) :=
  fun hg => prSI.to_comp.comp hg
 have ha := Primrec.nat_div.to_comp.comp (Computable.snd (α := Q) (β := ℕ)) (Computable.const 2)
 have hbv := hαF.comp (hτ.comp Computable.fst) ha
 have h2b := Primrec.nat_mul.to_comp.comp (Computable.const 2) hbv
 have hevenB : Computable (fun s : Q × ℕ =>
  if Nat.blt s.1.2.2.2 (2 * α s.1.2.2.1 (s.2 / 2)) then
   (Sum.inl (some false) : Option Bool ⊕ (ℕ × (List ℕ × ℕ)))
  else if Nat.beq s.1.2.2.2 (2 * α s.1.2.2.1 (s.2 / 2)) then Sum.inl (some true)
  else Sum.inr (s.1.2.1 + s.2 + 1,
   (s.1.2.2.1 ++ [s.2 / 2], s.1.2.2.2 - (2 * α s.1.2.2.1 (s.2 / 2) + 1)))) :=
  comp_if (prNB1.to_comp.comp (hrem.comp Computable.fst) h2b)
   (Computable.const (Sum.inl (some false)))
   (comp_if (prNB.to_comp.comp (hrem.comp Computable.fst) h2b)
    (Computable.const (Sum.inl (some true)))
    (prSI1.to_comp.comp (Computable.pair (Primrec.succ.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hpos.comp Computable.fst) Computable.snd))
     (Computable.pair (Primrec.list_append.to_comp.comp (hτ.comp Computable.fst)
       (Primrec.list_cons.to_comp.comp ha (Computable.const [])))
      (Primrec.nat_sub.to_comp.comp (hrem.comp Computable.fst) (Primrec.succ.to_comp.comp h2b))))))
 have hjp : Computable (fun s : Q × ℕ =>
  phMI (fun σ c => α σ c) s.1.2.2.1 (s.2 / 2)) :=
  comp_if (prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp ha (Computable.const 2)) (Computable.const 1))
   ha
   (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec₂.natPair.to_comp.comp
     (hαF.comp (hτ.comp Computable.fst) ((Primrec.fst.comp Primrec.unpair).to_comp.comp
       (Primrec.nat_div.to_comp.comp ha (Computable.const 2))))
     ((Primrec.snd.comp Primrec.unpair).to_comp.comp
      (Primrec.nat_div.to_comp.comp ha (Computable.const 2)))))
 have h2jp1 := Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hjp)
 have hoddB := comp_if (prNB1.to_comp.comp (hrem.comp Computable.fst) h2jp1)
   (Computable.const (Sum.inl (some false) : Option Bool ⊕ (ℕ × (List ℕ × ℕ))))
   (comp_if (prNB.to_comp.comp (hrem.comp Computable.fst) h2jp1)
    (Computable.const (Sum.inl (some true)))
    (hinl (Primrec.option_some.to_comp.comp (Computable.option_getD
     (Primrec.list_getElem?.to_comp.comp (hpr.comp Computable.fst) (Primrec.nat_add.to_comp.comp
       (Primrec.succ.to_comp.comp
        (Primrec.nat_add.to_comp.comp (hpos.comp Computable.fst) Computable.snd))
       (Primrec.nat_sub.to_comp.comp (hrem.comp Computable.fst)
        (Primrec.succ.to_comp.comp h2jp1))))
     (Computable.const false)))))
 have hsomeB := comp_if (prNB.to_comp.comp
   (Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)) (Computable.const 0))
  hevenB hoddB
 have hsomeC : Computable₂ (fun (q : Q) (r : ℕ) =>
  if Nat.beq (r % 2) 0 then
   let a := r / 2
   let b := α q.2.2.1 a
   if Nat.blt q.2.2.2 (2 * b) then (Sum.inl (some false) : Option Bool ⊕ (ℕ × (List ℕ × ℕ)))
   else if Nat.beq q.2.2.2 (2 * b) then Sum.inl (some true)
   else Sum.inr (q.2.1 + r + 1, (q.2.2.1 ++ [a], q.2.2.2 - (2 * b + 1)))
  else
   let j' := phMI (fun σ c => α σ c) q.2.2.1 (r / 2)
   if Nat.blt q.2.2.2 (2 * j' + 1) then Sum.inl (some false)
   else if Nat.beq q.2.2.2 (2 * j' + 1) then Sum.inl (some true)
   else Sum.inl (some ((q.1[q.2.1 + r + 1 + (q.2.2.2 - (2 * j' + 2))]?).getD false))) :=
  (hsomeB.of_eq fun _ => rfl).to₂
 have hoptC : Computable (fun q : Q =>
  match (List.range (phSB (fun σ b => (α σ).symm b) q.2.2.1 q.2.2.2 + 1)).find?
   (fun r => (q.1[q.2.1 + r]?).getD false) with
  | none => (Sum.inl (some false) : Option Bool ⊕ (ℕ × (List ℕ × ℕ)))
  | some r =>
   if Nat.beq (r % 2) 0 then
    let a := r / 2
    let b := α q.2.2.1 a
    if Nat.blt q.2.2.2 (2 * b) then Sum.inl (some false)
    else if Nat.beq q.2.2.2 (2 * b) then Sum.inl (some true)
    else Sum.inr (q.2.1 + r + 1, (q.2.2.1 ++ [a], q.2.2.2 - (2 * b + 1)))
   else
    let j' := phMI (fun σ c => α σ c) q.2.2.1 (r / 2)
    if Nat.blt q.2.2.2 (2 * j' + 1) then Sum.inl (some false)
    else if Nat.beq q.2.2.2 (2 * j' + 1) then Sum.inl (some true)
    else Sum.inl (some ((q.1[q.2.1 + r + 1 + (q.2.2.2 - (2 * j' + 2))]?).getD false))) :=
  (Computable.option_casesOn hfn (Computable.const (Sum.inl (some false))) hsomeC).of_eq
   fun q => by
    dsimp only
    cases (List.range (phSB (fun σ b => (α σ).symm b) q.2.2.1 q.2.2.2 + 1)).find?
     (fun r => (q.1[q.2.1 + r]?).getD false) <;> rfl
 exact (comp_if (prNB1.to_comp.comp (Primrec.list_length.to_comp.comp hpr) hlim)
  (Computable.const (Sum.inl none)) hoptC).of_eq fun _ => rfl
private def phRT (α : List ℕ → ℕ ≃ ℕ) (q : List Bool × ℕ) : Option Bool :=
 match (List.range (q.2 + 1)).foldl
  (fun st _ => match st with | Sum.inl res => Sum.inl res | Sum.inr s => phIS α (q.1, s))
  (Sum.inr (0, ([], q.2))) with
 | Sum.inl res => res
 | Sum.inr _ => some false
private lemma coPRT (α : List ℕ → ℕ ≃ ℕ)
 (hiterC : Computable (phIS α)) : Computable (phRT α) := by
 have hstep : Computable₂ (fun (q : List Bool × ℕ)
  (p : (Option Bool ⊕ (ℕ × (List ℕ × ℕ))) × ℕ) =>
  match p.1 with | Sum.inl res => Sum.inl res | Sum.inr s => phIS α (q.1, s)) := by
  have h1 : Computable (fun w : (List Bool × ℕ) × ((Option Bool ⊕ (ℕ × (List ℕ × ℕ))) × ℕ) =>
   match w.2.1 with
   | Sum.inl res => Sum.inl res
   | Sum.inr s => phIS α (w.1.1, s)) :=
   (Computable.sumCasesOn (Computable.fst.comp Computable.snd)
    (prSI.to_comp.comp Computable.snd).to₂
    (hiterC.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
     Computable.snd)).to₂).of_eq fun ⟨_, st, _⟩ => by cases st <;> rfl
  exact h1.to₂
 have hfold := coLF (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
   (Computable.snd (α := List Bool) (β := ℕ))))
  (prSI1.to_comp.comp (Computable.pair (Computable.const 0)
   (Computable.pair (Computable.const ([] : List ℕ)) Computable.snd)))
  hstep
 exact (Computable.sumCasesOn hfold Computable.snd.to₂
  (Computable.const (some false)).to₂).of_eq fun q => by
  unfold phRT; dsimp only
  cases (List.range (q.2 + 1)).foldl
   (fun st _ => match st with | Sum.inl res => Sum.inl res | Sum.inr s => phIS α (q.1, s))
   (Sum.inr (0, ([], q.2))) <;> rfl
private lemma phRTS (α : List ℕ → ℕ ≃ ℕ) (x : ℕ → Bool) (k : ℕ) :
 (∃ L₀, ∀ L ≥ L₀, phRT α (boolPrefix x L, k) = some (phiEval α x k)) ∧
 (∀ L b, phRT α (boolPrefix x L, k) = some b → b = phiEval α x k) := by
 let iterStep := phIS α
 let runTry : List Bool × ℕ → Option Bool := phRT α
 let tryEval : List Bool → ℕ → ℕ → List ℕ → ℕ → Option Bool :=
  fun pref fuel => Nat.rec (fun _ _ _ => some false)
   (fun _ rec pos τ rem =>
    let bnd := phSB (fun σ b => (α σ).symm b) τ rem
    if Nat.blt pref.length (pos + bnd + rem + 2) then none
    else
     match (List.range (bnd + 1)).find? (fun r => (pref[pos + r]?).getD false) with
     | none => some false
     | some r =>
      if Nat.beq (r % 2) 0 then
       let a := r / 2
       let b := α τ a
       if Nat.blt rem (2 * b) then some false
       else if Nat.beq rem (2 * b) then some true
       else rec (pos + r + 1) (τ ++ [a]) (rem - (2 * b + 1))
      else
       let j' := phMI (fun σ c => α σ c) τ (r / 2)
       if Nat.blt rem (2 * j' + 1) then some false
       else if Nat.beq rem (2 * j' + 1) then some true
       else some ((pref[pos + r + 1 + (rem - (2 * j' + 2))]?).getD false))
   fuel
 have htry_spec : ∀ (x : ℕ → Bool) fuel pos τ rem,
  (∃ L₀, ∀ L ≥ L₀, tryEval (boolPrefix x L) fuel pos τ rem =
   some (phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b) x fuel pos τ rem)) ∧
  (∀ L b, tryEval (boolPrefix x L) fuel pos τ rem = some b →
   b = phEA (fun σ c => α σ c) (fun σ b => (α σ).symm b) x fuel pos τ rem) := by
  intro x fuel
  induction fuel with
  | zero => intros; exact ⟨⟨0, fun _ _ => rfl⟩, fun _ _ h => (Option.some.inj h).symm⟩
  | succ fuel ih =>
   intro pos τ rem
   set bnd := phSB (fun σ b => (α σ).symm b) τ rem
   have hfeq : ∀ L, pos + bnd + rem + 2 ≤ L →
    (List.range (bnd + 1)).find? (fun r => ((boolPrefix x L)[pos + r]?).getD false) =
    (List.range (bnd + 1)).find? (fun r => x (pos + r)) := fun L hL => by
    have hall : ∀ r ∈ List.range (bnd + 1),
     ((boolPrefix x L)[pos + r]?).getD false = x (pos + r) := fun r hr => by
     rw [boPGE? x (by have := List.mem_range.mp hr; omega)]; rfl
    revert hall
    generalize List.range (bnd + 1) = ls
    intro hall; induction ls with
    | nil => rfl
    | cons r rs ihr =>
     simp only [List.find?_cons, hall r List.mem_cons_self]
     cases x (pos + r)
     · exact ihr fun s hs => hall s (List.mem_cons_of_mem _ hs)
     · rfl
   have hbody : ∀ L, pos + bnd + rem + 2 ≤ L → tryEval (boolPrefix x L) (fuel + 1) pos τ rem =
    match (List.range (bnd + 1)).find? (fun r => x (pos + r)) with
    | none => some false
    | some r =>
     if Nat.beq (r % 2) 0 then
      let a := r / 2
      let b := α τ a
      if Nat.blt rem (2 * b) then some false
      else if Nat.beq rem (2 * b) then some true
      else tryEval (boolPrefix x L) fuel (pos + r + 1) (τ ++ [a]) (rem - (2 * b + 1))
     else
      some (prependBits (List.replicate (2 * phMI (fun σ c => α σ c) τ (r / 2) + 1) false ++
        [true])
       (fun i => x (pos + r + 1 + i)) rem) := fun L hL => by
    have hnlt : Nat.blt (boolPrefix x L).length (pos + bnd + rem + 2) = false := by
     rw [boPL]
     cases hc : Nat.blt L (pos + bnd + rem + 2); · rfl
     have := (naBET1 _ _).mp hc; omega
    change (if Nat.blt (boolPrefix x L).length (pos + bnd + rem + 2) = true then none
     else _) = _
    rw [if_neg (by rw [hnlt]; exact Bool.false_ne_true)]
    have hfeqL := hfeq L hL; dsimp only [bnd] at hfeqL; rw [hfeqL]
    cases hfx : (List.range (phSB (fun σ b => (α σ).symm b) τ rem + 1)).find?
     (fun r => x (pos + r)) with
    | none => rfl
    | some r =>
     dsimp only
     have hrb : r ≤ bnd := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some hfx))
     cases hre : Nat.beq (r % 2) 0
     · simp only [Bool.false_eq_true, ↓reduceIte]
       set j' := phMI (fun σ c => α σ c) τ (r / 2)
       by_cases h1 : rem < 2 * j' + 1
       · have hlt2 : rem < (List.replicate (2 * j' + 1) false ++ [true]).length := by simp; omega
         have hlt1 : rem < (List.replicate (2 * j' + 1) false).length := by simp [h1]
         rw [if_pos ((naBET1 _ _).mpr h1)]; congr 1; unfold prependBits
         rw [List.getElem?_append_left hlt1, List.getElem?_replicate, if_pos h1]
       · have hnb : Nat.blt rem (2 * j' + 1) = false := by
          cases hc : Nat.blt rem (2 * j' + 1); · rfl
          exact absurd ((naBET1 _ _).mp hc) h1
         rw [if_neg (by rw [hnb]; exact Bool.false_ne_true)]
         by_cases h2 : rem = 2 * j' + 1
         · rw [if_pos ((naBET _ _).mpr h2)]
           have hlt2 : rem < (List.replicate (2 * j' + 1) false ++ [true]).length := by simp [h2]
           have hge1 : (List.replicate (2 * j' + 1) false).length ≤ rem := by simp [h2]
           simp [prependBits, h2]
         · have hne : Nat.beq rem (2 * j' + 1) = false := by
            cases hc : Nat.beq rem (2 * j' + 1); · rfl
            exact absurd ((naBET _ _).mp hc) h2
           rw [if_neg (by rw [hne]; exact Bool.false_ne_true)]
           have hge : (List.replicate (2 * j' + 1) false ++ [true]).length ≤ rem := by simp; omega
           have hix : pos + r + 1 + (rem - (2 * j' + 2)) < L := by omega
           rw [boPGE? x hix, Option.getD_some]; congr 1
           unfold prependBits; rw [List.getElem?_eq_none hge]
           simp only [List.length_append, List.length_replicate, List.length_singleton]
     · rfl
   refine ⟨?_, fun L b hb => ?_⟩
   · cases hfx : (List.range (bnd + 1)).find? (fun r => x (pos + r)) with
     | none =>
      exact ⟨pos + bnd + rem + 2, fun L hL => by
       rw [hbody L hL, hfx]; unfold phEA; dsimp only; rw [hfx]⟩
     | some r =>
      rcases (ih (pos + r + 1) (τ ++ [r / 2]) (rem - (2 * α τ (r / 2) + 1))).1 with
       ⟨L₁, hL₁⟩
      refine ⟨max (pos + bnd + rem + 2) L₁, fun L hL => ?_⟩
      rw [hbody L (le_trans (le_max_left _ _) hL), hfx]
      conv_rhs => unfold phEA; dsimp only; rw [hfx]
      dsimp only
      cases Nat.beq (r % 2) 0
      · rfl
      · simp only [↓reduceIte]
        split_ifs
        · rfl
        · rfl
        · exact hL₁ L (le_trans (le_max_right _ _) hL)
   · by_cases hL : pos + bnd + rem + 2 ≤ L
     · rw [hbody L hL] at hb; unfold phEA; dsimp only
       cases hfx : (List.range (phSB (fun σ b => (α σ).symm b) τ rem + 1)).find?
        (fun r => x (pos + r)) with
       | none => rw [hfx] at hb; exact (Option.some.inj hb).symm
       | some r =>
        rw [hfx] at hb; dsimp only at hb ⊢
        cases hre : Nat.beq (r % 2) 0
        · rw [if_neg Bool.false_ne_true]
          rw [if_neg (by rw [hre]; exact Bool.false_ne_true)] at hb
          exact (Option.some.inj hb).symm
        · rw [if_pos rfl]; rw [if_pos hre] at hb
          split_ifs at hb ⊢
          · exact (Option.some.inj hb).symm
          · exact (Option.some.inj hb).symm
          · exact (ih _ _ _).2 L b hb
     · have hlt : Nat.blt (boolPrefix x L).length (pos + bnd + rem + 2) = true := by
        rw [boPL]; exact (naBET1 _ _).mpr (by omega)
       change (if Nat.blt (boolPrefix x L).length (pos + bnd + rem + 2) = true then
        none else _) = some b at hb
       simp [hlt] at hb
 let iterStep := phIS α
 let runTry : List Bool × ℕ → Option Bool := fun pk =>
  let final := (List.range (pk.2 + 1)).foldl
   (fun st _ => match st with
    | Sum.inl res => Sum.inl res
    | Sum.inr s => iterStep (pk.1, s))
   (Sum.inr (0, ([], pk.2)))
  match final with
  | Sum.inl res => res
  | Sum.inr _ => some false
 have hrun_eq : ∀ pref k, runTry (pref, k) = tryEval pref (k + 1) 0 [] k := fun pref k => by
  suffices hs : ∀ fuel pos τ rem, (match (List.range fuel).foldl
    (fun st _ => match st with | Sum.inl res => Sum.inl res | Sum.inr s => iterStep (pref, s))
    (Sum.inr (pos, (τ, rem))) with
   | Sum.inl res => res
   | Sum.inr _ => some false) = tryEval pref fuel pos τ rem from hs (k + 1) 0 [] k
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
   intro pos τ rem
   have hconst : ∀ (res : Option Bool) (l : List ℕ),
    l.foldl (fun st _ => match st with
     | Sum.inl r => Sum.inl r | Sum.inr s => iterStep (pref, s)) (Sum.inl res) =
     Sum.inl res := fun res l => by induction l <;> simp [*]
   rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
   have hfg : ∀ (init : Option Bool ⊕ (ℕ × (List ℕ × ℕ))) (l : List ℕ),
    l.foldl (fun st x => match st with
     | Sum.inl r => Sum.inl r | Sum.inr s => iterStep (pref, s)) init =
    (List.range l.length).foldl (fun st _ => match st with
     | Sum.inl r => Sum.inl r | Sum.inr s => iterStep (pref, s)) init := by
    intro init l; induction l generalizing init with
    | nil => rfl
    | cons _ ls ihs =>
     rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_cons,
      List.foldl_map, ihs]
   rw [hfg, List.length_range]
   have hstep_cases : ∀ (o : Option Bool), (match (List.range fuel).foldl
     (fun st _ => match st with | Sum.inl r => Sum.inl r | Sum.inr s => iterStep (pref, s))
     (Sum.inl o) with
     | Sum.inl res => res | Sum.inr _ => some false) = o :=
    fun o => by rw [hconst]
   unfold tryEval; dsimp only [iterStep, phIS]
   by_cases h1 : Nat.blt pref.length (pos + phSB (fun σ b => (α σ).symm b) τ rem + rem + 2) = true
   · rw [if_pos h1, if_pos h1]; exact hstep_cases none
   · rw [if_neg h1, if_neg h1]
     cases (List.range (phSB (fun σ b => (α σ).symm b) τ rem + 1)).find?
      (fun r => (pref[pos + r]?).getD false) with
     | none => exact hstep_cases (some false)
     | some r =>
      dsimp only
      cases hre : Nat.beq (r % 2) 0
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        split_ifs <;> exact hstep_cases _
      · rw [if_pos rfl, if_pos rfl]
        by_cases hb1 : Nat.blt rem (2 * α τ (r / 2)) = true
        · rw [if_pos hb1, if_pos hb1]; exact hstep_cases _
        · rw [if_neg hb1, if_neg hb1]
          by_cases hb2 : Nat.beq rem (2 * α τ (r / 2)) = true
          · rw [if_pos hb2, if_pos hb2]; exact hstep_cases _
          · rw [if_neg hb2, if_neg hb2]
            exact ih (pos + r + 1) (τ ++ [r / 2]) (rem - (2 * α τ (r / 2) + 1))
 refine ⟨?_, fun L b hb => (htry_spec x (k + 1) 0 [] k).2 L b (hrun_eq _ k ▸ hb)⟩
 rcases (htry_spec x (k + 1) 0 [] k).1 with ⟨L₀, hL₀⟩
 exact ⟨L₀, fun L hL => (hrun_eq (boolPrefix x L) k).trans (hL₀ L hL)⟩
private lemma coLFN {β' : Type} [Primcodable β'] {fl : β' → List ℕ}
 {fp : β' → ℕ → Bool} (hfl : Computable fl) (hfp : Computable₂ fp) :
 Computable (fun z => (fl z).find? (fp z)) :=
 (coLF hfl (Computable.const none) (Computable.option_casesOn (Computable.fst.comp Computable.snd)
   (Computable.cond (hfp.comp Computable.fst (Computable.snd.comp Computable.snd))
    (Primrec.option_some.to_comp.comp (Computable.snd.comp Computable.snd))
    (Computable.const none))
   (Primrec.option_some.to_comp.comp Computable.snd).to₂).to₂).of_eq fun z => by
  suffices h : ∀ (l : List ℕ) (init : Option ℕ), l.foldl (fun acc r => Option.casesOn acc
    (cond (fp z r) (some r) none) some) init =
   match init with | some v => some v | none => l.find? (fp z) from
   h (fl z) none
  intro l; induction l with
  | nil => intro init; cases init <;> rfl
  | cons r rs ihr =>
   intro init; cases init with
   | some v => rw [List.foldl_cons]; exact ihr (some v)
   | none => rw [List.foldl_cons, List.find?_cons]; cases fp z r; exacts [ihr none, ihr (some r)]
private lemma coPEH (α : List ℕ → ℕ ≃ ℕ) (φ : (ℕ → Bool) ≃ₜ (ℕ → Bool))
 (hφ_eq : ∀ x, φ x = phiEval α x)
 (hcomp : Computable (fun q : List ℕ × ℕ => (α q.1 q.2, (α q.1).symm q.2))) :
 ∃ c : OracleCode, DefinesCantorHomeo c φ := by
 have hαF : Computable₂ (fun τ a => α τ a) := (Computable.fst.comp hcomp).to₂
 have hαI : Computable₂ (fun τ b => (α τ).symm b) := (Computable.snd.comp hcomp).to₂
 have hBnd : Computable₂ (phSB (fun σ b => (α σ).symm b)) := by
  have hmap : Computable (fun p : List ℕ × ℕ =>
   (List.range (p.2 + 1)).map fun b => (α p.1).symm b) :=
   coLM (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
    (hαI.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  have haBnd : Computable (fun p : List ℕ × ℕ =>
   ((List.range (p.2 + 1)).map fun b => (α p.1).symm b).foldl max 0 + 1) :=
   Primrec.succ.to_comp.comp (coLF hmap (Computable.const 0)
     (Primrec.nat_max.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂)
  have hkBnd := Primrec.nat_max.to_comp.comp haBnd (Primrec.succ.to_comp.comp Computable.snd)
  have hk1 := Primrec.succ.to_comp.comp hkBnd
  exact (Primrec.nat_max.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) haBnd)
   (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 4) hk1) hk1)
    (Computable.const 4))).to₂
 let stepCode : ℕ → ℕ := fun _ => 0
 rcases exRBP with ⟨cPref, hcPref⟩
 let iterStep := phIS α
 let runTry : List Bool × ℕ → Option Bool := phRT α
 have hiterC : Computable iterStep := coPIS α hαF hBnd (@coLFN)
 have hrunC : Computable runTry := coPRT α hiterC
 have hrunArg : Computable (fun p : ℕ =>
  runTry ((Encodable.decode (α := List Bool) p.unpair.2).getD [], p.unpair.1)) :=
  hrunC.comp (Computable.pair (Computable.option_getD (Primrec.decode.to_comp.comp
    (Primrec.snd.comp Primrec.unpair).to_comp) (Computable.const []))
   (Primrec.fst.comp Primrec.unpair).to_comp)
 have htestC : Computable (fun p : ℕ =>
  match runTry ((Encodable.decode (α := List Bool) p.unpair.2).getD [], p.unpair.1) with
  | some _ => 0
  | none => 1) :=
  (Computable.option_casesOn hrunArg (Computable.const 1) (Computable.const 0).to₂).of_eq
   fun p => by
    cases runTry ((Encodable.decode (α := List Bool) p.unpair.2).getD [], p.unpair.1) <;> rfl
 have houtC : Computable (fun p : ℕ =>
  match runTry ((Encodable.decode (α := List Bool) p.unpair.2).getD [], p.unpair.1) with
  | some true => 2
  | _ => 1) :=
  (Computable.option_casesOn hrunArg (Computable.const 1)
   (Computable.cond Computable.snd (Computable.const 2) (Computable.const 1)).to₂).of_eq
   fun p => by
    cases ho : runTry ((Encodable.decode (α := List Bool) p.unpair.2).getD [], p.unpair.1) with
    | none => rfl
    | some b => cases b <;> rfl
 rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp htestC.partrec) with ⟨cTest, hcTest⟩
 rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp houtC.partrec) with ⟨cOut, hcOut⟩
 let qTest : OracleCode := .comp (emPC cTest) (.pair .left (.comp cPref .right))
 let findL : OracleCode := .comp (.rfind' qTest) (.pair orI .zero)
 let cPhi : OracleCode := .comp (emPC cOut) (.pair orI (.comp cPref findL))
 refine ⟨cPhi, fun x n => ?_⟩
 have hcode : ∀ k, cond (φ x k) 2 1 ∈ evalOracle x cPhi k := fun k => by
  have hpref_eq : ∀ L, evalOracle x cPref L = Part.some (Encodable.encode (boolPrefix x L)) :=
   fun L => Part.eq_some_iff.mpr (hcPref x L)
  have hct_eq : ∀ q, cTest.eval q = Part.some (match runTry
    ((Encodable.decode (α := List Bool) q.unpair.2).getD [], q.unpair.1) with
    | some _ => 0 | none => 1) := fun q => by rw [hcTest]; rfl
  have hco_eq : ∀ q, cOut.eval q = Part.some (match runTry
    ((Encodable.decode (α := List Bool) q.unpair.2).getD [], q.unpair.1) with
    | some true => 2 | _ => 1) := fun q => by rw [hcOut]; rfl
  have hq_eq : ∀ L, evalOracle x qTest (Nat.pair k L) =
   Part.some (match runTry (boolPrefix x L, k) with
    | some _ => 0 | none => 1) := fun L => by
   simp [qTest, evalOracle, evOEP, hct_eq, hpref_eq, Seq.seq,
    Part.map_eq_map, pfSB, Nat.unpair_pair, Encodable.encodek]
  rcases (phRTS α x k).1 with ⟨L₀, hL₀⟩
  have hexL : ∃ L, (runTry (boolPrefix x L, k)).isSome = true :=
   ⟨L₀, by dsimp only [runTry]; rw [hL₀ L₀ le_rfl]; rfl⟩
  let Lmin := Nat.find hexL
  have hmin_ok : (runTry (boolPrefix x Lmin, k)).isSome = true := Nat.find_spec hexL
  rcases Option.isSome_iff_exists.mp hmin_ok with ⟨b, hb⟩
  have hbeq : b = φ x k := hφ_eq x ▸ (phRTS α x k).2 Lmin b hb
  have hfind_eq : Lmin ∈ evalOracle x findL k := by
   have hp_eq : evalOracle x (.pair orI .zero) k = Part.some (Nat.pair k 0) := by
    ext v; simp [evalOracle, evOI, pfPA, Seq.seq, Part.map_eq_map]
   change Lmin ∈ evalOracle x (.pair orI .zero) k >>= evalOracle x (.rfind' qTest)
   rw [hp_eq, pfSB]
   simp only [evalOracle, Nat.unpaired, Nat.unpair_pair, add_zero, Part.map_eq_map,
    Part.mem_map_iff, exists_eq_right, hq_eq]
   refine Nat.mem_rfind.mpr ⟨by simp [hb], fun {j} hj => ?_⟩
   have hno := Nat.find_min hexL hj
   cases hr : runTry (boolPrefix x j, k) with
   | none => simp; rfl
   | some _ => simp [hr] at hno
  change cond (φ x k) 2 1 ∈ (evalOracle x (.pair orI (.comp cPref findL)) k) >>=
   evalOracle x (emPC cOut)
  rw [pfMB]
  refine ⟨Nat.pair k (Encodable.encode (boolPrefix x Lmin)), ?_, ?_⟩
  · simp only [evalOracle, evOI, Seq.seq, Part.map_eq_map, Part.map_some,
     pfMB, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff, exists_eq_left]
    exact ⟨Encodable.encode (boolPrefix x Lmin), ⟨Lmin, hfind_eq, hcPref x Lmin⟩, rfl⟩
  · rw [evOEP, hco_eq, Part.mem_some_iff]
    rw [Nat.unpair_pair, Encodable.encodek, Option.getD_some, hb, hbeq]
    cases φ x k <;> rfl
 have hself : ∀ m, IsNthEmission cPhi x m m := isNEE fun s => ⟨φ x s, hcode s⟩
 exact ⟨n, hself n, fun s hs => isNEA (hself n) s (Nat.lt_succ_of_lt hs), hcode n⟩
private lemma trHCO {S₁ S₂ : List ℕ → Bool} (α : List ℕ → ℕ ≃ ℕ) (hpres : ∀ (τ : List ℕ) (a : ℕ),
  S₁ (τ ++ [a]) = S₂ (apAS α τ ++ [α τ a])) :
 ∃ φ : (ℕ → Bool) ≃ₜ (ℕ → Bool), (∀ x, φ (treeHomeo S₁ x) = treeHomeo S₂ (φ x)) ∧
  (Computable (fun p : List ℕ × ℕ => (α p.1 p.2, (α p.1).symm p.2)) →
   ∃ e : ℕ, DefinesCantorHomeo (decodeOracle e) φ) := by
 let ψ : List ℕ → List ℕ := apAS α
 have hψ_nil : ψ [] = [] := rfl
 have hψ_snoc : ∀ (τ : List ℕ) (a : ℕ), ψ (τ ++ [a]) = ψ τ ++ [α τ a] := fun τ a => by
  have hfold : ∀ (u : List ℕ) (m : ℕ), m ≤ u.length →
   (List.range m).foldl (fun acc i => acc ++ [α (u.take i) ((u[i]?).getD 0)]) [] =
    ψ (u.take m) := by
   intro u m hm
   have hlen : (u.take m).length = m := by simp [hm]
   cases hm0 : u.take m with
   | nil =>
    have : m = 0 := by rw [← hlen, hm0]; rfl
    subst this; rfl
   | cons c cs =>
    have hrew : ψ (c :: cs) = (List.range (c :: cs).length).foldl
     (fun acc i => acc ++ [α ((c :: cs).take i) (((c :: cs)[i]?).getD 0)]) [] := rfl
    rw [hrew, ← hm0, hlen]
    refine liFC (fun acc i hi => ?_) []
    have him : i < m := List.mem_range.mp hi
    rw [List.take_take, Nat.min_eq_left (le_of_lt him), List.getElem?_take_of_lt him]
  have hne : τ ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil τ (List.cons_ne_nil a [])
  have hdef : ψ (τ ++ [a]) = (List.range (τ ++ [a]).length).foldl
   (fun acc i => acc ++ [α ((τ ++ [a]).take i) (((τ ++ [a])[i]?).getD 0)]) [] := by
   cases h : τ ++ [a] with
   | nil => exact absurd h hne
   | cons c cs => rfl
  rw [hdef, List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
   List.foldl_cons, List.foldl_nil, hfold (τ ++ [a]) τ.length (by simp), List.take_left]
  simp
 let invSeq : List ℕ → List ℕ := fun list =>
  (List.range list.length).foldl (fun acc i => acc ++ [(α acc).symm ((list[i]?).getD 0)]) []
 let β : List ℕ → ℕ ≃ ℕ := fun σ => (α (invSeq σ)).symm
 have hinvSeq_snoc : ∀ (σ : List ℕ) (b : ℕ),
  invSeq (σ ++ [b]) = invSeq σ ++ [(α (invSeq σ)).symm b] := fun σ b => by
  have hfold : ∀ (v : List ℕ) (m : ℕ), m ≤ v.length →
   (List.range m).foldl (fun acc i => acc ++ [(α acc).symm ((v[i]?).getD 0)]) [] =
    invSeq (v.take m) := by
   intro v m hm
   have hlen : (v.take m).length = m := by simp [hm]
   cases hm0 : v.take m with
   | nil =>
    have hm' : m = 0 := by rw [← hlen, hm0]; rfl
    subst hm'; rfl
   | cons c cs =>
    have hrew : invSeq (c :: cs) = (List.range (c :: cs).length).foldl
     (fun acc i => acc ++ [(α acc).symm (((c :: cs)[i]?).getD 0)]) [] := rfl
    rw [hrew, ← hm0, hlen]
    exact liFC (fun acc i hi => by rw [List.getElem?_take_of_lt (List.mem_range.mp hi)]) []
  have hdef : invSeq (σ ++ [b]) = (List.range (σ ++ [b]).length).foldl
   (fun acc i => acc ++ [(α acc).symm (((σ ++ [b])[i]?).getD 0)]) [] := by
   cases h : σ ++ [b] with
   | nil => simp at h
   | cons c cs => rfl
  rw [hdef, List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
   List.foldl_cons, List.foldl_nil, hfold (σ ++ [b]) σ.length (by simp), List.take_left]
  simp
 have hinv_left : ∀ τ, invSeq (ψ τ) = τ := fun τ => by
  induction τ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ a ih => rw [hψ_snoc, hinvSeq_snoc, ih, Equiv.symm_apply_apply]
 have hβ_eq : ∀ σ, apAS β σ = invSeq σ := fun σ => by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih =>
   have hsnoc : apAS β (σ ++ [b]) = apAS β σ ++ [β σ b] := by
    have hfold : ∀ (u : List ℕ) (m : ℕ), m ≤ u.length →
     (List.range m).foldl (fun acc i => acc ++ [β (u.take i) ((u[i]?).getD 0)]) [] =
      apAS β (u.take m) := by
     intro u m hm
     have hlen : (u.take m).length = m := by simp [hm]
     cases hm0 : u.take m with
     | nil =>
     have hm' : m = 0 := by rw [← hlen, hm0]; rfl
     subst hm'; rfl
     | cons c cs =>
      have hr : apAS β (c :: cs) = (List.range (c :: cs).length).foldl
       (fun acc i => acc ++ [β ((c :: cs).take i) (((c :: cs)[i]?).getD 0)]) [] := rfl
      rw [hr, ← hm0, hlen]
      exact liFC (fun acc i hi => by
       have him : i < m := List.mem_range.mp hi
       rw [List.take_take, Nat.min_eq_left (le_of_lt him), List.getElem?_take_of_lt him]) []
    have hd : apAS β (σ ++ [b]) = (List.range (σ ++ [b]).length).foldl
     (fun acc i => acc ++ [β ((σ ++ [b]).take i) (((σ ++ [b])[i]?).getD 0)]) [] := by
     cases h : σ ++ [b] with | nil => simp at h | cons _ _ => rfl
    rw [hd, List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
     List.foldl_cons, List.foldl_nil, hfold (σ ++ [b]) σ.length (by simp), List.take_left]
    simp
   rw [hsnoc, ih, hinvSeq_snoc]
 have hinv_right : ∀ σ, ψ (apAS β σ) = σ := fun σ => by
  rw [hβ_eq]
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ b ih => rw [hinvSeq_snoc, hψ_snoc, ih, Equiv.apply_symm_apply]
 let mapIdx : (List ℕ → ℕ ≃ ℕ) → List ℕ → ℕ → ℕ := fun γ τ j =>
  if Nat.beq (j % 2) 1 then j
  else 2 * Nat.pair (γ τ (j / 2).unpair.1) (j / 2).unpair.2
 have hmapIdx_inv : ∀ τ j, mapIdx β (ψ τ) (mapIdx α τ j) = j := fun τ j => by
  simp only [mapIdx]
  cases hodd : Nat.beq (j % 2) 1
  · have hj : 2 * (j / 2) = j := by
     have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
     omega
    have hm : (2 * Nat.pair (α τ (j / 2).unpair.1) (j / 2).unpair.2) % 2 = 0 := by omega
    have hd : (2 * Nat.pair (α τ (j / 2).unpair.1) (j / 2).unpair.2) / 2 =
     Nat.pair (α τ (j / 2).unpair.1) (j / 2).unpair.2 := by omega
    simp [hm, hd, β, hinv_left, Nat.pair_unpair, hj]
  · simp [hodd]
 have hmapIdx_rinv : ∀ σ j, mapIdx α (apAS β σ) (mapIdx β σ j) = j := fun σ j => by
  simp only [mapIdx, hβ_eq]
  cases hodd : Nat.beq (j % 2) 1
  · have hj : 2 * (j / 2) = j := by
     have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
     omega
    have hm : (2 * Nat.pair (β σ (j / 2).unpair.1) (j / 2).unpair.2) % 2 = 0 := by omega
    have hd : (2 * Nat.pair (β σ (j / 2).unpair.1) (j / 2).unpair.2) / 2 =
     Nat.pair (β σ (j / 2).unpair.1) (j / 2).unpair.2 := by omega
    simp [hm, hd, β, Nat.pair_unpair, hj]
  · simp [hodd]
 let isInfEven : (ℕ → Bool) → Prop := fun x =>
  (∀ τ j z, x ≠ prependBits (transitPrefix τ j) z) ∧
  (∀ τ, x ≠ treeVertexPoint τ)
 have hnonTr_cases : ∀ x : ℕ → Bool, (∃ τ j z, x = prependBits (transitPrefix τ j) z) ∨
  (∃ τ, x = treeVertexPoint τ) ∨
  (∃ g : ℕ → ℕ, ∀ m, treeCodeWord (seqPrefix g m) <+:
   boolPrefix x (treeCodeWord (seqPrefix g m)).length) := by
  intro x
  by_cases htr : ∃ τ j z, x = prependBits (transitPrefix τ j) z
  · exact Or.inl htr
  · push Not at htr
    by_cases hfin : ∃ τ, x = treeVertexPoint τ
    · exact Or.inr (Or.inl hfin)
    · push Not at hfin
      right; right
      have hnext : ∀ τ : List ℕ, treeCodeWord τ <+: boolPrefix x (treeCodeWord τ).length →
       ∃ a : ℕ, treeCodeWord (τ ++ [a]) <+:
        boolPrefix x (treeCodeWord (τ ++ [a])).length := fun τ hτ => by
       have hex1 : ∃ r : ℕ, x ((treeCodeWord τ).length + r) = true := by
        by_contra hno; push Not at hno
        refine hfin τ (funext fun i => ?_)
        by_cases hi : i < (treeCodeWord τ).length
        · rcases hτ with ⟨_, heq⟩
          have := congrArg (fun l => l[i]?) heq.symm
          rw [boPGE? x hi, List.getElem?_append_left hi] at this
          simp [treeVertexPoint, prependBits, ← this]
        · have hge := Nat.le_of_not_lt hi
          have := hno (i - (treeCodeWord τ).length)
          rw [show (treeCodeWord τ).length + (i - (treeCodeWord τ).length) = i by omega] at this
          cases hx : x i
          · simp [treeVertexPoint, prependBits, List.getElem?_eq_none hge]
          · exact absurd hx this
       let r := Nat.find hex1
       have hr1 : x ((treeCodeWord τ).length + r) = true := Nat.find_spec hex1
       have hr0 : ∀ s < r, x ((treeCodeWord τ).length + s) = false := fun s hs => by
        cases hx : x ((treeCodeWord τ).length + s)
        · rfl
        · exact absurd hx (Nat.find_min hex1 hs)
       have heven : r % 2 = 0 := by
        by_contra hodd
        have hr_eq : r = 2 * (r / 2) + 1 := by omega
        refine htr τ (r / 2) (fun i => x ((treeCodeWord τ).length + r + 1 + i)) (funext fun i => ?_)
        by_cases hiw : i < (treeCodeWord τ).length
        · rcases hτ with ⟨_, heq⟩
          have := congrArg (fun l => l[i]?) heq.symm
          rw [boPGE? x hiw, List.getElem?_append_left hiw] at this
          simp [transitPrefix, prependBits, List.getElem?_append_left hiw, ← this]
        · have hge := Nat.le_of_not_lt hiw
          by_cases hir : i - (treeCodeWord τ).length < r
          · have h0 := hr0 (i - (treeCodeWord τ).length) hir
            rw [show (treeCodeWord τ).length + (i - (treeCodeWord τ).length) = i by omega] at h0
            have hlt2 : i < (treeCodeWord τ ++ List.replicate (2 * (r / 2) + 1) false).length :=
             by simp; omega
            simp [transitPrefix, prependBits, h0, -List.append_assoc,
             List.getElem?_append_left hlt2, List.getElem?_append_right hge,
             show i - (treeCodeWord τ).length < 2 * (r / 2) + 1 by omega]
          · by_cases hieq : i - (treeCodeWord τ).length = r
            · have hi_eq : i = (treeCodeWord τ).length + r := by omega
              rw [hi_eq, hr1]; simp [transitPrefix, prependBits, ← hr_eq]
            · have hge2 : (transitPrefix τ (r / 2)).length ≤ i := by simp [transitPrefix]; omega
              simp only [prependBits, List.getElem?_eq_none hge2]
              simp only [transitPrefix, List.length_append, List.length_replicate,
               List.length_singleton]
              exact congrArg x (by omega)
       refine ⟨r / 2, [], ?_⟩
       rw [List.append_nil]
       refine List.ext_getElem? fun i => ?_
       have hlen : (treeCodeWord (τ ++ [r / 2])).length = (treeCodeWord τ).length + r + 1 := by
        simp [trCWA, treeCodeWord]; omega
       by_cases hi : i < (treeCodeWord (τ ++ [r / 2])).length
       · rw [boPGE? x hi]
         by_cases hiw : i < (treeCodeWord τ).length
         · rcases hτ with ⟨_, heq⟩
           have := congrArg (fun l => l[i]?) heq.symm
           rw [boPGE? x hiw, List.getElem?_append_left hiw] at this
           rw [trCWA, List.getElem?_append_left hiw, this]
         · have hge := Nat.le_of_not_lt hiw
           rw [trCWA, List.getElem?_append_right hge]; simp only [treeCodeWord]
           by_cases hir : i - (treeCodeWord τ).length < 2 * (r / 2)
           · rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hir),
              List.getElem?_replicate, if_pos hir]
             have h0 := hr0 (i - (treeCodeWord τ).length) (by omega)
             rw [show (treeCodeWord τ).length + (i - (treeCodeWord τ).length) = i by omega] at h0
             rw [h0]
           · have hieq : i - (treeCodeWord τ).length = 2 * (r / 2) := by omega
             have hi_eq : i = (treeCodeWord τ).length + r := by omega
             have hgeR : (List.replicate (2 * (r / 2)) false).length ≤
              i - (treeCodeWord τ).length := by simp [hieq]
             rw [List.getElem?_append_right hgeR, hieq, List.length_replicate, Nat.sub_self,
              hi_eq, hr1]; rfl
       · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (by rw [boPL]; omega)]
      choose nxt hnxt using fun (s : {τ : List ℕ //
       treeCodeWord τ <+: boolPrefix x (treeCodeWord τ).length}) => hnext s.1 s.2
      let chain : ℕ → {τ : List ℕ //
       treeCodeWord τ <+: boolPrefix x (treeCodeWord τ).length} := fun m =>
       Nat.rec ⟨[], List.nil_prefix⟩ (fun _ s => ⟨s.1 ++ [nxt s], hnxt s⟩) m
      refine ⟨fun m => nxt (chain m), fun m => ?_⟩
      have hch : seqPrefix (fun j => nxt (chain j)) m = (chain m).1 := by
       induction m with
       | zero => rfl
       | succ m ih => simp [seqPrefix, ih, chain]
      rw [hch]; exact (chain m).2
 let φMap := phiEval α
 let ψMap := phiEval β
 have hpref_to_prep : ∀ (u : List ℕ) (x : ℕ → Bool),
  treeCodeWord u <+: boolPrefix x (treeCodeWord u).length →
  ∃ y, x = prependBits (treeCodeWord u) y := fun u x hp =>
  ⟨fun i => x ((treeCodeWord u).length + i), funext fun i => by
   by_cases hi : i < (treeCodeWord u).length
   · rcases hp with ⟨_, heq⟩
     have := congrArg (fun l => l[i]?) heq.symm
     rw [boPGE? x hi, List.getElem?_append_left hi] at this; simp [prependBits, ← this]
   · simp only [prependBits, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
     congr 1; omega⟩
 have hcw_ge : ∀ v : List ℕ, v.length ≤ (treeCodeWord v).length := fun v => by
  induction v with
  | nil => rfl
  | cons b v ih => simp [treeCodeWord]; omega
 have hlinv : Function.LeftInverse ψMap φMap := fun x => by
  rcases hnonTr_cases x with ⟨τ, j, z, rfl⟩ | ⟨τ, rfl⟩ | ⟨g, hg⟩
  · simp only [φMap, ψMap, phET]
    have hmi : phMI (fun σ c => β σ c) (ψ τ) (phMI (fun σ c => α σ c) τ j) = j := hmapIdx_inv τ j
    have hsq : apAS β (ψ τ) = τ := (hβ_eq (ψ τ)).trans (hinv_left τ)
    rw [hmi, hsq]
  · change phiEval β (phiEval α _) = _; rw [phEV, phEV, hβ_eq, hinv_left]
  · funext k
    rcases hpref_to_prep (seqPrefix g (k + 1)) x (hg (k + 1)) with ⟨y, hxy⟩
    have hlen : (seqPrefix g (k + 1)).length = k + 1 := sePL g (k + 1)
    have hφ_pref : ∃ y', φMap x = prependBits (treeCodeWord (ψ (seqPrefix g (k + 1)))) y' := by
     refine hpref_to_prep _ (φMap x) ⟨[], ?_⟩
     rw [List.append_nil]
     refine List.ext_getElem? fun i => ?_
     set L := (treeCodeWord (ψ (seqPrefix g (k + 1)))).length
     by_cases hi : i < L
     · rw [boPGE? _ hi]
       rcases hpref_to_prep (seqPrefix g (max (k + 1) (i + 1))) x (hg _) with ⟨y₂, hx₂⟩
       have h1 : φMap x i = treeVertexPoint (ψ (seqPrefix g (max (k + 1) (i + 1)))) i := by
        conv_lhs => rw [hx₂]
        exact phEIP α _ y₂ i (by rw [sePL]; omega)
       have hsp : ∃ rest, ψ (seqPrefix g (max (k + 1) (i + 1))) =
        ψ (seqPrefix g (k + 1)) ++ rest := by
        suffices hs : ∀ M ≥ k + 1, ∃ rest, ψ (seqPrefix g M) = ψ (seqPrefix g (k + 1)) ++ rest
         from hs _ (le_max_left _ _)
        intro M hM; induction M, hM using Nat.le_induction with
        | base => exact ⟨[], by simp⟩
        | succ m _ ihm =>
         rcases ihm with ⟨rest, hr⟩
         rw [seqPrefix, hψ_snoc, hr, List.append_assoc]; exact ⟨rest ++ [_], rfl⟩
       rcases hsp with ⟨rest, hr⟩
       rw [h1, hr]
       simp [treeVertexPoint, trCWA, prependBits, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
     · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (by rw [boPL]; omega)]
    rcases hφ_pref with ⟨y', hφy⟩
    have hlenψ : (ψ (seqPrefix g (k + 1))).length = k + 1 := by
     have : ∀ u, (ψ u).length = u.length := fun u => by
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u a ih => rw [hψ_snoc]; simp [ih]
     rw [this, hlen]
    change phiEval β (φMap x) k = x k
    rw [hφy, phEIP β _ y' k (by omega), hβ_eq, hinv_left]
    conv_rhs => rw [hxy]
    have hkw : k < (treeCodeWord (seqPrefix g (k + 1))).length :=
     lt_of_lt_of_le (by omega) (hlen ▸ hcw_ge _)
    simp [treeVertexPoint, prependBits, List.getElem?_eq_getElem hkw]
 have hrinv : Function.RightInverse ψMap φMap := fun x => by
  rcases hnonTr_cases x with ⟨σ, j, z, rfl⟩ | ⟨σ, rfl⟩ | ⟨g, hg⟩
  · simp only [φMap, ψMap, phET]
    have hmi : phMI (fun τ c => α τ c) (apAS β σ)
     (phMI (fun τ c => β τ c) σ j) = j := hmapIdx_rinv σ j
    change prependBits (transitPrefix (ψ (apAS β σ)) _) z = _; rw [hmi, hinv_right]
  · change phiEval α (phiEval β _) = _; rw [phEV, phEV]
    exact congrArg treeVertexPoint (hinv_right σ)
  · funext k
    rcases hpref_to_prep (seqPrefix g (k + 1)) x (hg (k + 1)) with ⟨y, hxy⟩
    have hlen : (seqPrefix g (k + 1)).length = k + 1 := sePL g (k + 1)
    have hψ_pref : ∃ y', ψMap x =
     prependBits (treeCodeWord (apAS β (seqPrefix g (k + 1)))) y' := by
     refine hpref_to_prep _ (ψMap x) ⟨[], ?_⟩
     rw [List.append_nil]
     refine List.ext_getElem? fun i => ?_
     set L := (treeCodeWord (apAS β (seqPrefix g (k + 1)))).length
     by_cases hi : i < L
     · rw [boPGE? _ hi]
       rcases hpref_to_prep (seqPrefix g (max (k + 1) (i + 1))) x (hg _) with ⟨y₂, hx₂⟩
       have h1 : ψMap x i =
        treeVertexPoint (apAS β (seqPrefix g (max (k + 1) (i + 1)))) i := by
        conv_lhs => rw [hx₂]
        exact phEIP β _ y₂ i (by rw [sePL]; omega)
       have hsp : ∃ rest, apAS β (seqPrefix g (max (k + 1) (i + 1))) =
        apAS β (seqPrefix g (k + 1)) ++ rest := by
        suffices hs : ∀ M ≥ k + 1, ∃ rest, apAS β (seqPrefix g M) =
         apAS β (seqPrefix g (k + 1)) ++ rest from hs _ (le_max_left _ _)
        intro M hM; induction M, hM using Nat.le_induction with
        | base => exact ⟨[], by simp⟩
        | succ m _ ihm =>
         rcases ihm with ⟨rest, hr⟩
         rw [hβ_eq] at hr ⊢; rw [seqPrefix, hinvSeq_snoc, hr, List.append_assoc]
         exact ⟨rest ++ [_], rfl⟩
       rcases hsp with ⟨rest, hr⟩
       rw [h1, hr]
       simp [treeVertexPoint, trCWA, prependBits, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi]
     · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (by rw [boPL]; omega)]
    rcases hψ_pref with ⟨y', hψy⟩
    have hlenβ : (apAS β (seqPrefix g (k + 1))).length = k + 1 := by
     rw [hβ_eq]
     have : ∀ u, (invSeq u).length = u.length := fun u => by
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u b ih => rw [hinvSeq_snoc]; simp [ih]
     rw [this, hlen]
    change phiEval α (ψMap x) k = x k
    rw [hψy, phEIP α _ y' k (by omega)]; change treeVertexPoint (ψ _) k = _; rw [hinv_right]
    conv_rhs => rw [hxy]
    have hkw : k < (treeCodeWord (seqPrefix g (k + 1))).length :=
     lt_of_lt_of_le (by omega) (hlen ▸ hcw_ge _)
    simp [treeVertexPoint, prependBits, List.getElem?_eq_getElem hkw]
 let φ : (ℕ → Bool) ≃ₜ (ℕ → Bool) := ⟨⟨φMap, ψMap, hlinv, hrinv⟩, coPE α, coPE β⟩
 have hconj : ∀ x, φ (treeHomeo S₁ x) = treeHomeo S₂ (φ x) := fun x => by
  by_cases htr : ∃ τ j z, x = prependBits (transitPrefix τ j) z
  · rcases htr with ⟨τ, j, z, rfl⟩
    change phiEval α (treeHomeoMap S₁ _) = treeHomeoMap S₂ (phiEval α _)
    rw [trHMT, phET, phET, trHMT]
    change prependBits (transitPrefix (ψ (transitStepFwd S₁ τ j).1)
     (phMI (fun σ c => α σ c) (transitStepFwd S₁ τ j).1 (transitStepFwd S₁ τ j).2)) z =
     prependBits (transitPrefix (transitStepFwd S₂ (ψ τ) (phMI (fun σ c => α σ c) τ j)).1
      (transitStepFwd S₂ (ψ τ) (phMI (fun σ c => α σ c) τ j)).2) z
    suffices hs : (ψ (transitStepFwd S₁ τ j).1,
     phMI (fun σ c => α σ c) (transitStepFwd S₁ τ j).1 (transitStepFwd S₁ τ j).2) =
     transitStepFwd S₂ (ψ τ) (phMI (fun σ c => α σ c) τ j) by
     rw [← hs]
    unfold transitStepFwd phMI
    cases hodd : Nat.beq (j % 2) 1
    · set a := (j / 2).unpair.1
      set idx := (j / 2).unpair.2
      have hm : (2 * Nat.pair (α τ a) idx) % 2 = 0 := by omega
      have hd : (2 * Nat.pair (α τ a) idx) / 2 = Nat.pair (α τ a) idx := by omega
      have hpa : S₁ (τ ++ [(j / 2).unpair.1]) = S₂ (ψ τ ++ [α τ a]) := hpres τ a
      simp only [Bool.false_eq_true, ↓reduceIte, hpa, hm, Nat.beq, hd, Nat.unpair_pair]
      cases hs2 : S₂ (ψ τ ++ [α τ a])
      · have hj2 : 2 * (j / 2) = j := by
         have : j % 2 ≠ 1 := fun h1 => by rw [h1] at hodd; cases hodd
         omega
        simp only [Bool.false_eq_true, ↓reduceIte, hodd, Prod.mk.injEq, true_and]; rfl
      · have hm2 : (2 * Nat.pair a (idx + 1)) % 2 = 0 := by omega
        have hd2 : (2 * Nat.pair a (idx + 1)) / 2 = Nat.pair a (idx + 1) := by omega
        simp only [↓reduceIte]; rw [hm2]
        simp only [Nat.beq, Bool.false_eq_true, ↓reduceIte]; rw [hd2]; simp [Nat.unpair_pair]
    · simp only [↓reduceIte, hodd]
      cases hrev : τ.reverse with
      | nil =>
       have hτ : τ = [] := List.reverse_eq_nil_iff.mp hrev
       subst hτ; simp [hψ_nil, hodd]
      | cons a revSig =>
       have hτ : τ = revSig.reverse ++ [a] := by
        rw [← List.reverse_reverse τ, hrev, List.reverse_cons]
       have hψτ : ψ τ = ψ revSig.reverse ++ [α revSig.reverse a] := by
        rw [hτ]; exact hψ_snoc revSig.reverse a
       have hsp : S₁ (revSig.reverse ++ [a]) = S₂ (ψ revSig.reverse ++ [α revSig.reverse a]) :=
        hpres revSig.reverse a
       rw [← hτ, ← hψτ] at hsp
       have hrevψ : (ψ τ).reverse = α revSig.reverse a :: (ψ revSig.reverse).reverse := by
        rw [hψτ]; simp
       simp only [hrevψ, hsp]
       cases S₂ (ψ τ)
       · simp [hodd]
       · simp only [↓reduceIte]
         cases j / 2 with
         | zero =>
          have hm : (2 * Nat.pair a 0) % 2 = 0 := by omega
          have hd : (2 * Nat.pair a 0) / 2 = Nat.pair a 0 := by omega
          simp [hm, hd, Nat.unpair_pair]
         | succ m =>
          have hm : (2 * m + 1) % 2 = 1 := by omega
          have hd : (2 * m + 1) / 2 = m := by omega
          simp [hm]
  · push Not at htr
    have htr2 : ∀ σ j z, φ x ≠ prependBits (transitPrefix σ j) z := fun σ j z h => by
     have := congrArg ψMap h
     change ψMap (φMap x) = _ at this
     have hlx : ψMap (φMap x) = x := congrFun (id (funext hlinv)) x
     rw [hlx] at this; dsimp only [ψMap] at this; rw [phET] at this; exact htr _ _ _ this
    change φ (treeHomeoMap S₁ x) = treeHomeoMap S₂ (φ x); rw [trHMN S₁ htr, trHMN S₂ htr2]
 refine ⟨φ, hconj, fun hcomp => ?_⟩
 rcases coPEH α φ (fun _ => rfl) hcomp with ⟨c, hc⟩
 exact ⟨encodeOracle c, (decodeOracle_encodeOracle_bijection.1 c).symm ▸ hc⟩

/-- Exact dynamical classification of the heteroclinic Cantor homeomorphisms `treeHomeo S`: for
all even-child rooted trees `S_1, S_2`, `treeHomeo S_1` and `treeHomeo S_2` are topologically
conjugate in `Homeo({0, 1}^Nat)` if and only if `S_1` and `S_2` are isomorphic as rooted trees. -/
theorem treeHomeo_conjugate_iff_rootedTreesIso {S₁ S₂ : List ℕ → Bool}
    (hS₁ : IsEvenChildTree S₁) (hS₂ : IsEvenChildTree S₂) :
    AreTopologicallyConjugate (treeHomeo S₁) (treeHomeo S₂) ↔ RootedTreesIso S₁ S₂ := by
 refine ⟨isOTH hS₁.1 hS₂.1, ?_⟩
 rintro ⟨ψ, hroot, hbij, hpref⟩
 have hchild : ∀ τ, S₁ τ = true → ∃ e : ℕ ≃ ℕ, ∀ a, S₁ (τ ++ [a]) = S₂ (ψ τ ++ [e a]) ∧
   (S₁ (τ ++ [a]) = true → ψ (τ ++ [a]) = ψ τ ++ [e a]) := by
  intro τ hτ
  have hψτ : S₂ (ψ τ) = true := hbij.mapsTo hτ
  have hsnoc : ∀ a, S₁ (τ ++ [a]) = true → ∃ b, S₂ (ψ τ ++ [b]) = true ∧
   ψ (τ ++ [a]) = ψ τ ++ [b] := fun a ha => by
   have hp : ψ τ <+: ψ (τ ++ [a]) := (hpref τ hτ (τ ++ [a]) ha).mp (List.prefix_append _ _)
   rcases hp with ⟨d, hd⟩
   cases d with
   | nil =>
    rw [List.append_nil] at hd
    have := hbij.injOn hτ ha hd
    have := congrArg List.length this; simp at this
   | cons b rest =>
    cases rest with
    | nil => exact ⟨b, hd ▸ hbij.mapsTo ha, hd.symm⟩
    | cons c rest' =>
     have hmid : S₂ (ψ τ ++ [b]) = true := roTPC hS₂.1 ⟨c :: rest', by simp [List.append_assoc]⟩
       (hd ▸ hbij.mapsTo ha)
     rcases hbij.surjOn hmid with ⟨w, hw, hψw⟩
     have hp1 : τ <+: w := (hpref τ hτ w hw).mpr (hψw ▸ List.prefix_append _ _)
     have hp2 : w <+: τ ++ [a] := (hpref w hw (τ ++ [a]) ha).mpr
      (by rw [hψw, ← hd]; exact ⟨c :: rest', by simp [List.append_assoc]⟩)
     rcases hp1 with ⟨d₁, rfl⟩
     rcases hp2 with ⟨d₂, hd₂⟩
     rw [List.append_assoc] at hd₂
     have hdd : d₁ ++ d₂ = [a] := List.append_cancel_left hd₂
     cases d₁ with
     | nil =>
      simp only [List.append_nil] at hψw
      have := congrArg List.length hψw; simp at this
     | cons x xs =>
      cases xs with
      | nil =>
       simp only [List.singleton_append, List.cons.injEq] at hdd
       rcases hdd with ⟨rfl, hd₂nil⟩
       rw [hd₂nil, List.append_nil] at hd₂; rw [hψw] at hd; simp at hd
      | cons y ys => simp at hdd
  let A₁ : Set ℕ := {a | S₁ (τ ++ [a]) = true}
  let A₂ : Set ℕ := {b | S₂ (ψ τ ++ [b]) = true}
  have hf : ∀ a : A₁, ∃ b : A₂, ψ (τ ++ [a.1]) = ψ τ ++ [b.1] := fun ⟨a, ha⟩ => by
   rcases hsnoc a ha with ⟨b, hb, heq⟩; exact ⟨⟨b, hb⟩, heq⟩
  choose fC hfC using hf
  have hfC_bij : Function.Bijective fC := by
   refine ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq => Subtype.ext ?_, fun ⟨b, hb⟩ => ?_⟩
   · have h1 := (hfC ⟨a₁, h₁⟩).trans ((congrArg (fun z : A₂ => ψ τ ++ [z.1]) heq).trans
      (hfC ⟨a₂, h₂⟩).symm)
     have h2 := hbij.injOn h₁ h₂ h1
     simpa using h2
   · rcases hbij.surjOn hb with ⟨w, hw, hψw⟩
     have hp : τ <+: w := (hpref τ hτ w hw).mpr (hψw ▸ List.prefix_append _ _)
     rcases hp with ⟨d, rfl⟩
     cases d with
     | nil =>
      rw [List.append_nil] at hψw
      have := congrArg List.length hψw; simp at this
     | cons a rest =>
      cases rest with
      | nil =>
       refine ⟨⟨a, hw⟩, Subtype.ext ?_⟩
       have := (hfC ⟨a, hw⟩).symm.trans hψw
       simpa using this
      | cons c cs =>
       have hma : S₁ (τ ++ [a]) = true := roTPC hS₁.1 ⟨c :: cs, by simp [List.append_assoc]⟩ hw
       rcases hsnoc a hma with ⟨b', _, hψa⟩
       have hp2 : ψ (τ ++ [a]) <+: ψ (τ ++ (a :: c :: cs)) :=
        (hpref _ hma _ hw).mp ⟨c :: cs, by simp [List.append_assoc]⟩
       rw [hψa, hψw] at hp2
       rcases hp2 with ⟨e', he'⟩
       have hlen := congrArg List.length he'
       simp only [List.length_append, List.length_singleton] at hlen
       have he0 : e' = [] := List.eq_nil_of_length_eq_zero (by omega)
       rw [he0, List.append_nil] at he'
       have := hbij.injOn hma hw (by rw [hψa, hψw, he'])
       have := congrArg List.length this; simp at this
  let eA : A₁ ≃ A₂ := Equiv.ofBijective fC hfC_bij
  have hinf₁ : A₁ᶜ.Infinite := Set.infinite_of_injective_forall_mem
   (f := fun k => 2 * k + 1)
     (fun k₁ k₂ (h : 2 * k₁ + 1 = 2 * k₂ + 1) => by omega)
       fun k (hm : S₁ (τ ++ [2 * k + 1]) = true) =>
   by have := hS₁.2 τ (2 * k + 1) hm; omega
  have hinf₂ : A₂ᶜ.Infinite := Set.infinite_of_injective_forall_mem
   (f := fun k => 2 * k + 1)
     (fun k₁ k₂ (h : 2 * k₁ + 1 = 2 * k₂ + 1) => by omega)
       fun k (hm : S₂ (ψ τ ++ [2 * k + 1]) = true)
     =>
   by have := hS₂.2 (ψ τ) (2 * k + 1) hm; omega
  rcases exINE hinf₁ with ⟨eC₁⟩
  rcases exINE hinf₂ with ⟨eC₂⟩
  let eC : (↑A₁ᶜ : Type) ≃ (↑A₂ᶜ : Type) := eC₁.symm.trans eC₂
  have htotF : ∀ a : ℕ, ∃ b : ℕ,
   (∀ ha : a ∈ A₁, b = (eA ⟨a, ha⟩).1) ∧ (∀ ha : a ∉ A₁, b = (eC ⟨a, ha⟩).1) := fun a => by
   by_cases ha : a ∈ A₁
   · exact ⟨(eA ⟨a, ha⟩).1, fun _ => rfl, fun hn => absurd ha hn⟩
   · exact ⟨(eC ⟨a, ha⟩).1, fun hp => absurd hp ha, fun _ => rfl⟩
  choose eF heF using htotF
  have heF_bij : Function.Bijective eF := by
   refine ⟨fun a₁ a₂ heq => ?_, fun b => ?_⟩
   · by_cases h1 : a₁ ∈ A₁ <;> by_cases h2 : a₂ ∈ A₁
     · rw [(heF a₁).1 h1, (heF a₂).1 h2] at heq
       exact congrArg Subtype.val (eA.injective (Subtype.ext heq))
     · rw [(heF a₁).1 h1, (heF a₂).2 h2] at heq
       exact absurd (heq ▸ (eA ⟨a₁, h1⟩).2) (eC ⟨a₂, h2⟩).2
     · rw [(heF a₁).2 h1, (heF a₂).1 h2] at heq
       exact absurd (heq.symm ▸ (eA ⟨a₂, h2⟩).2) (eC ⟨a₁, h1⟩).2
     · rw [(heF a₁).2 h1, (heF a₂).2 h2] at heq
       exact congrArg Subtype.val (eC.injective (Subtype.ext heq))
   · by_cases hb : b ∈ A₂
     · let a := eA.symm ⟨b, hb⟩
       exact ⟨a.1, by rw [(heF a.1).1 a.2]; exact congrArg Subtype.val (eA.apply_symm_apply _)⟩
     · let a := eC.symm ⟨b, hb⟩
       exact ⟨a.1, by rw [(heF a.1).2 a.2]; exact congrArg Subtype.val (eC.apply_symm_apply _)⟩
  refine ⟨Equiv.ofBijective eF heF_bij, fun a => ?_⟩
  change S₁ (τ ++ [a]) = S₂ (ψ τ ++ [eF a]) ∧ (S₁ (τ ++ [a]) = true → ψ (τ ++ [a]) = ψ τ ++ [eF a])
  by_cases ha : a ∈ A₁
  · have h1 : S₁ (τ ++ [a]) = true := ha
    have h2 : S₂ (ψ τ ++ [eF a]) = true := by rw [(heF a).1 ha]; exact (eA ⟨a, ha⟩).2
    exact ⟨h1.trans h2.symm, fun _ => by rw [(heF a).1 ha]; exact hfC ⟨a, ha⟩⟩
  · have h1 : S₁ (τ ++ [a]) = false := Bool.eq_false_iff.mpr ha
    have h2 : S₂ (ψ τ ++ [eF a]) = false := Bool.eq_false_iff.mpr (by
     rw [(heF a).2 ha]; exact (eC ⟨a, ha⟩).2)
    exact ⟨h1.trans h2.symm, fun h => absurd h ha⟩
 have htotA : ∀ τ : List ℕ, ∃ e : ℕ ≃ ℕ, S₁ τ = true → ∀ a, S₁ (τ ++ [a]) = S₂ (ψ τ ++ [e a]) ∧
   (S₁ (τ ++ [a]) = true → ψ (τ ++ [a]) = ψ τ ++ [e a]) := fun τ => by
  by_cases hτ : S₁ τ = true
  · rcases hchild τ hτ with ⟨e, he⟩; exact ⟨e, fun _ => he⟩
  · exact ⟨Equiv.refl ℕ, fun h => absurd h hτ⟩
 choose α hα using htotA
 have hseq_snoc : ∀ τ a, apAS α (τ ++ [a]) = apAS α τ ++ [α τ a] := fun τ a => by
  have hfold : ∀ (u : List ℕ) (m : ℕ), m ≤ u.length →
   (List.range m).foldl (fun acc i => acc ++ [α (u.take i) ((u[i]?).getD 0)]) [] =
    apAS α (u.take m) := by
   intro u m hm
   have hlen : (u.take m).length = m := by simp [hm]
   cases hm0 : u.take m with
   | nil =>
    have hm' : m = 0 := by rw [← hlen, hm0]; rfl
    subst hm'; rfl
   | cons c cs =>
    have hr : apAS α (c :: cs) = (List.range (c :: cs).length).foldl
     (fun acc i => acc ++ [α ((c :: cs).take i) (((c :: cs)[i]?).getD 0)]) [] := rfl
    rw [hr, ← hm0, hlen]
    exact liFC (fun acc i hi => by
     have him := List.mem_range.mp hi
     rw [List.take_take, Nat.min_eq_left (le_of_lt him), List.getElem?_take_of_lt him]) []
  have hd : apAS α (τ ++ [a]) = (List.range (τ ++ [a]).length).foldl
   (fun acc i => acc ++ [α ((τ ++ [a]).take i) (((τ ++ [a])[i]?).getD 0)]) [] := by
   cases h : τ ++ [a] with | nil => simp at h | cons _ _ => rfl
  rw [hd, List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
   List.foldl_cons, List.foldl_nil, hfold (τ ++ [a]) τ.length (by simp), List.take_left]; simp
 have hseq_iff : ∀ τ, (S₁ τ = true ↔ S₂ (apAS α τ) = true) ∧
  (S₁ τ = true → apAS α τ = ψ τ) := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil => exact ⟨by simp [apAS, hS₁.1.1, hS₂.1.1], fun _ => hroot.symm⟩
  | append_singleton τ a ih =>
   rw [hseq_snoc]
   by_cases hτ : S₁ τ = true
   · rw [ih.2 hτ]
     have sp := (hα τ hτ a)
     exact ⟨by rw [sp.1], fun ha => (sp.2 ha).symm⟩
   · have hτ2 : ¬S₂ (apAS α τ) = true := ih.1.not.mp hτ
     have h1 : ¬S₁ (τ ++ [a]) = true := fun h => hτ (hS₁.1.2 τ a h)
     have h2 : ¬S₂ (apAS α τ ++ [α τ a]) = true := fun h => hτ2 (hS₂.1.2 _ _ h)
     exact ⟨⟨fun h => absurd h h1, fun h => absurd h h2⟩, fun h => absurd h h1⟩
 have hpres : ∀ τ a, S₁ (τ ++ [a]) = S₂ (apAS α τ ++ [α τ a]) := fun τ a => by
  rw [← hseq_snoc]
  cases h1 : S₁ (τ ++ [a]) <;> cases h2 : S₂ (apAS α (τ ++ [a]))
  · rfl
  · exact absurd ((hseq_iff (τ ++ [a])).1.mpr h2) (by simp [h1])
  · exact absurd ((hseq_iff (τ ++ [a])).1.mp h1) (by simp [h2])
  · rfl
 rcases trHCO α hpres with ⟨φ, hφ, _⟩
 exact ⟨φ, hφ⟩

/-- Out-degree obstruction excluding inverse conjugacy: if `S_2` has at least two distinct
children at the root `[]`, then `treeHomeo S_1` is never topologically conjugate to `(treeHomeo
S_2).symm`. -/
theorem treeHomeo_not_conjugate_symm (S₁ S₂ : List ℕ → Bool) {a₁ a₂ : ℕ}
    (hne : a₁ ≠ a₂) (ha₁ : S₂ [a₁] = true) (ha₂ : S₂ [a₂] = true) :
    ¬AreTopologicallyConjugate (treeHomeo S₁) (treeHomeo S₂).symm := by
 rintro ⟨φ, hφ⟩
 have hsymm_het : ∀ p q, HasHeteroclinicOrbit (treeHomeo S₂).symm p q ↔
  HasHeteroclinicOrbit (treeHomeo S₂) q p := fun p q =>
  ⟨fun ⟨h, x, hn, hp⟩ => ⟨h.symm, x, hp, hn⟩, fun ⟨h, x, hn, hp⟩ => ⟨h.symm, x, hp, hn⟩⟩
 have h1 : HasHeteroclinicOrbit (treeHomeo S₂).symm (treeVertexPoint [])
  (treeVertexPoint [a₁]) := (hsymm_het _ _).mpr
  ((treeHomeo_heteroclinic_iff S₂ _ _).mpr ⟨[], a₁, ha₁, rfl, rfl⟩)
 have h2 : HasHeteroclinicOrbit (treeHomeo S₂).symm (treeVertexPoint [])
  (treeVertexPoint [a₂]) := (hsymm_het _ _).mpr
  ((treeHomeo_heteroclinic_iff S₂ _ _).mpr ⟨[], a₂, ha₂, rfl, rfl⟩)
 have hp1 : HasHeteroclinicOrbit (treeHomeo S₁) (φ.symm (treeVertexPoint []))
  (φ.symm (treeVertexPoint [a₁])) := (heC hφ).mpr (by simpa using h1)
 have hp2 : HasHeteroclinicOrbit (treeHomeo S₁) (φ.symm (treeVertexPoint []))
  (φ.symm (treeVertexPoint [a₂])) := (heC hφ).mpr (by simpa using h2)
 rcases (treeHomeo_heteroclinic_iff S₁ _ _).mp hp1 with ⟨σ₁, b₁, _, he1, hq1⟩
 rcases (treeHomeo_heteroclinic_iff S₁ _ _).mp hp2 with ⟨σ₂, b₂, _, he2, hq2⟩
 have hσσ : σ₁ = σ₂ := List.append_inj_left' (trVPI (he1.symm.trans he2))
  rfl
 subst hσσ
 have hq : treeVertexPoint [a₁] = treeVertexPoint [a₂] := φ.symm.injective (hq1.trans hq2.symm)
 exact hne (by simpa using trVPI hq)

/-- The strict Kleene-Brouwer linear ordering `<_KB` on finite sequences `List Nat`, with unique top
element `[]`. -/
def kbLt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: u, b :: v => if Nat.beq a b then kbLt u v else Nat.blt a b

/-- A rooted tree `T : List Nat -> Bool` is ill-founded (has an infinite branch) if there exists
`g : Nat -> Nat` such that `seqPrefix g m in T` for every `m : Nat`. -/
def HasInfiniteBranch (T : List ℕ → Bool) : Prop :=
  ∃ g : ℕ → ℕ, ∀ m : ℕ, T (seqPrefix g m) = true

/-- Directed edge relation of the augmented Kleene-Brouwer graph `G_T` on `Option (List Nat)`, where
`none` denotes the apex `infty` and `some u` denotes `u in T`. -/
def kbGraphEdge (T : List ℕ → Bool) : Option (List ℕ) → Option (List ℕ) → Bool
  | Option.none, Option.none => true
  | Option.none, Option.some w => T w
  | Option.some _, Option.none => false
  | Option.some u, Option.some v => T u && T v && kbLt v u

/-- Even-child `aleph_0`-replicated path unfolding of `kbGraphEdge T` from a starting vertex
`src`, encoding each step `(w, mult) in Option (List Nat) x Nat` by the even label `2 *
pair(encode w, mult)`. -/
def kbUnfoldFrom (T : List ℕ → Bool) : Option (List ℕ) → List ℕ → Bool
  | _, [] => true
  | src, a :: rest =>
      Nat.beq (a % 2) 0 &&
        match Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 with
        | Option.none => false
        | Option.some dst => kbGraphEdge T src dst && kbUnfoldFrom T dst rest

/-- Left reduction tree `S_1(T)`, unfolding `G_T` from the Kleene-Brouwer top vertex `some []`. -/
def kbLeftTree (T : List ℕ → Bool) (σ : List ℕ) : Bool :=
  kbUnfoldFrom T (Option.some []) σ

/-- Right reduction tree `S_2(T)`, unfolding `G_T` from the ill-founded apex `none = infty`. -/
def kbRightTree (T : List ℕ → Bool) (σ : List ℕ) : Bool :=
  kbUnfoldFrom T Option.none σ

private lemma kbLI : ∀ u : List ℕ, kbLt u u = false
 | [] => rfl
 | a :: u => by simp [kbLt, kbLI u]
private lemma kbLT : ∀ {u v w : List ℕ}, kbLt u v = true → kbLt v w = true → kbLt u w = true
 | [], _, _, h, _ => by cases h
 | _ :: _, [], [], _, h => by cases h
 | _ :: _, [], _ :: _, h, h2 => by cases h2
 | _ :: _, _ :: _, [], _, _ => rfl
 | a :: u, b :: v, c :: w, h1, h2 => by
  simp only [kbLt] at h1 h2 ⊢
  by_cases hab : a = b
  · subst hab; simp only [Nat.beq_refl, ↓reduceIte] at h1
    by_cases hac : a = c
    · subst hac; simp only [Nat.beq_refl, ↓reduceIte] at h2 ⊢; exact kbLT h1 h2
    · have hne : Nat.beq a c = false := by
       cases hc : Nat.beq a c; · rfl
       exact absurd ((naBET _ _).mp hc) hac
      simpa [hne] using h2
  · have hne : Nat.beq a b = false := by
     cases hc : Nat.beq a b; · rfl
     exact absurd ((naBET _ _).mp hc) hab
    simp only [hne, Bool.false_eq_true, ↓reduceIte, naBET1] at h1
    by_cases hbc : b = c
    · subst hbc
      have hnec : Nat.beq a b = false := hne
      simp [hnec, (naBET1 a b).mpr h1]
    · have hne2 : Nat.beq b c = false := by
       cases hc : Nat.beq b c; · rfl
       exact absurd ((naBET _ _).mp hc) hbc
      simp only [hne2, Bool.false_eq_true, ↓reduceIte, naBET1] at h2
      have hnec : Nat.beq a c = false := by
       cases hc : Nat.beq a c; · rfl
       have := (naBET _ _).mp hc; omega
      simp [hnec, (naBET1 a c).mpr (lt_trans h1 h2)]
private lemma kbLT1 : ∀ u v : List ℕ, kbLt u v = true ∨ u = v ∨ kbLt v u = true
 | [], [] => Or.inr (Or.inl rfl)
 | [], _ :: _ => Or.inr (Or.inr rfl)
 | _ :: _, [] => Or.inl rfl
 | a :: u, b :: v => by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · left
    have hne : Nat.beq a b = false := by
     cases hc : Nat.beq a b; · rfl
     have := (naBET _ _).mp hc; omega
    simp [kbLt, hne, (naBET1 a b).mpr hlt]
  · simp only [kbLt, Nat.beq_refl, ↓reduceIte, List.cons.injEq, true_and]; exact kbLT1 u v
  · right; right
    have hne : Nat.beq b a = false := by
     cases hc : Nat.beq b a; · rfl
     have := (naBET _ _).mp hc; omega
    simp [kbLt, hne, (naBET1 b a).mpr hgt]
private lemma kbLAC : ∀ (p u v : List ℕ), kbLt (p ++ u) (p ++ v) = kbLt u v
 | [], _, _ => rfl
 | a :: p, u, v => by simp [kbLt, kbLAC p u v]
private lemma kbLS (u : List ℕ) (a : ℕ) : kbLt (u ++ [a]) u = true := by
  simpa [kbLt] using kbLAC u [a] []
private lemma prKL : Primrec₂ kbLt := by
 let step : List ℕ × List ℕ → Bool := fun p =>
  let n := min p.1.length p.2.length
  match (List.range n).find? (fun i => !Nat.beq ((p.1[i]?).getD 0) ((p.2[i]?).getD 0)) with
  | some i => Nat.blt ((p.1[i]?).getD 0) ((p.2[i]?).getD 0)
  | none => Nat.blt p.2.length p.1.length
 have hfindP : ∀ {α : Type} [Primcodable α] {fl : α → List ℕ} {fp : α → ℕ → Bool},
  Primrec fl → Primrec₂ fp → Primrec (fun z => (fl z).find? (fp z)) :=
  fun {α} _ {fl fp} hfl hfp =>
   (Primrec.list_foldl hfl (Primrec.const none)
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
     (Primrec.cond (hfp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const none))
     (Primrec.option_some.comp Primrec.snd).to₂).to₂).of_eq fun z => by
    suffices h : ∀ (l : List ℕ) (init : Option ℕ), l.foldl (fun acc r => Option.casesOn acc
      (cond (fp z r) (some r) none) some) init =
     match init with | some v => some v | none => l.find? (fp z) from
     h (fl z) none
    intro l; induction l with
    | nil => intro init; cases init <;> rfl
    | cons r rs ihr =>
     intro init; cases init with
     | some v => rw [List.foldl_cons]; exact ihr (some v)
     | none => rw [List.foldl_cons, List.find?_cons]; cases fp z r; exacts [ihr none, ihr (some r)]
 have hn : Primrec (fun p : List ℕ × List ℕ => min p.1.length p.2.length) :=
  Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
   (Primrec.list_length.comp Primrec.snd)
 have hg1 : ∀ {α : Type} [Primcodable α] {fl : α → List ℕ} {fi : α → ℕ},
  Primrec fl → Primrec fi → Primrec (fun z => ((fl z)[fi z]?).getD 0) := fun hfl hfi =>
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hfl hfi) (Primrec.const 0)
 have hfn : Primrec (fun p : List ℕ × List ℕ =>
  (List.range (min p.1.length p.2.length)).find? fun i =>
   !Nat.beq ((p.1[i]?).getD 0) ((p.2[i]?).getD 0)) :=
  hfindP (Primrec.list_range.comp hn) (Primrec.not.comp (prNB.comp
    (hg1 (α := (List ℕ × List ℕ) × ℕ) (Primrec.fst.comp Primrec.fst) Primrec.snd)
   (hg1 (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
 have hstep : Primrec step := (Primrec.option_casesOn hfn
   (prNB1.comp (Primrec.list_length.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst))
   (prNB1.comp (hg1 (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (hg1 (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun p => by
   dsimp only [step]
   cases (List.range (min p.1.length p.2.length)).find?
    fun i => !Nat.beq ((p.1[i]?).getD 0) ((p.2[i]?).getD 0) <;> rfl
 refine hstep.of_eq fun p => ?_
 rcases p with ⟨u, v⟩
 induction u generalizing v with
 | nil => simp [step, kbLt, Nat.blt, Nat.ble]
 | cons a u ih =>
  cases v with
  | nil => simp [step, kbLt, (naBET1 0 (u.length + 1)).mpr (Nat.succ_pos _)]
  | cons b v =>
   have hmin : min (a :: u).length (b :: v).length = min u.length v.length + 1 := by
    simp [Nat.succ_min_succ]
   simp only [step, kbLt, hmin, List.range_succ_eq_map, List.find?_cons,
    List.getElem?_cons_zero, Option.getD_some]
   cases hab : Nat.beq a b
   · simp
   · simp only [Bool.not_true, List.find?_map]
     have hcomp : ((fun k => !Nat.beq (((a :: u)[k]?).getD 0) (((b :: v)[k]?).getD 0)) ∘ Nat.succ) =
      fun i => !Nat.beq ((u[i]?).getD 0) ((v[i]?).getD 0) := by
      funext i; simp
     rw [hcomp]
     have hiu := ih v
     simp only [step] at hiu
     cases hfi : (List.range (min u.length v.length)).find?
      (fun i => !Nat.beq ((u[i]?).getD 0) ((v[i]?).getD 0)) with
     | some i => rw [hfi] at hiu; exact hiu
     | none =>
      rw [hfi] at hiu; dsimp only at hiu
      have hbl : Nat.blt (b :: v).length (a :: u).length = Nat.blt v.length u.length := by
       simp only [List.length_cons]
       by_cases h : v.length < u.length
       · rw [(naBET1 _ _).mpr h, (naBET1 _ _).mpr (Nat.succ_lt_succ h)]
       · cases c1 : Nat.blt (v.length + 1) (u.length + 1) <;>
          cases c2 : Nat.blt v.length u.length
         · rfl
         · exact absurd ((naBET1 _ _).mp c2) h
         · have := (naBET1 _ _).mp c1; omega
         · rfl
      rw [hbl]; exact hiu

/-- The Kleene-Brouwer characterization of ill-foundedness: a rooted tree `T` on `Nat` has an
infinite branch if and only if `(T, <_KB)` admits an infinite strictly descending chain. -/
theorem kleene_brouwer_illFounded_iff {T : List ℕ → Bool} (hT : IsRootedTree T) :
    HasInfiniteBranch T ↔
      ∃ c : ℕ → List ℕ, (∀ k : ℕ, T (c k) = true) ∧ ∀ k : ℕ, kbLt (c (k + 1)) (c k) = true := by
 refine ⟨fun ⟨g, hg⟩ => ⟨fun k => seqPrefix g k, hg, fun k => kbLS (seqPrefix g k) (g k)⟩,
  fun ⟨c, hcT, hdesc⟩ => ?_⟩
 have hstep : ∀ (p : List ℕ) (K : ℕ), (∀ k ≥ K, p <+: c k) →
  ∃ (a : ℕ) (K' : ℕ), ∀ k ≥ K', p ++ [a] <+: c k := by
  intro p K hp
  have hnonempty : ∀ k ≥ K + 1, ∃ a rest, c k = p ++ (a :: rest) := fun k hk => by
   rcases hp k (by omega) with ⟨d, hd⟩
   rcases hp (k - 1) (by omega) with ⟨d₀, hd₀⟩
   have hdlt : kbLt (c k) (c (k - 1)) = true := by
    have : k - 1 + 1 = k := by omega
    rw [← this]; exact hdesc (k - 1)
   rw [← hd, ← hd₀, kbLAC] at hdlt
   cases d with
   | nil => simp [kbLt] at hdlt
   | cons a rest => exact ⟨a, rest, hd.symm⟩
  choose hd tl hspec using fun j : ℕ =>
   hnonempty (K + 1 + j) (by omega)
  have hanti : ∀ j : ℕ, hd (j + 1) ≤ hd j := fun j => by
   have hlt := hdesc (K + 1 + j)
   have he1 := hspec j
   have he2 := hspec (j + 1)
   rw [show K + 1 + j + 1 = K + 1 + (j + 1) by omega] at hlt
   rw [he1, he2, kbLAC] at hlt; simp only [kbLt] at hlt
   cases hab : Nat.beq (hd (j + 1)) (hd j)
   · simp only [hab, Bool.false_eq_true, ↓reduceIte, naBET1] at hlt; omega
   · exact le_of_eq ((naBET _ _).mp hab)
  have hanti_le : ∀ {i j : ℕ}, i ≤ j → hd j ≤ hd i := fun {i j} hij => by
   induction hij with
   | refl => exact le_rfl
   | @step m _ ih => exact le_trans (hanti m) ih
  let S : Set ℕ := {v | ∃ j : ℕ, hd j = v}
  have hex_min : S.Nonempty := ⟨hd 0, 0, rfl⟩
  let a := Nat.lt_wfRel.wf.min S hex_min
  rcases Nat.lt_wfRel.wf.min_mem S hex_min with ⟨j₀, hj₀⟩
  refine ⟨a, K + 1 + j₀, fun k hk => ?_⟩
  let j := k - (K + 1)
  have hjk : K + 1 + j = k := by omega
  have hge : j₀ ≤ j := by omega
  have hle : hd j ≤ a := by
   change hd j ≤ Nat.lt_wfRel.wf.min S hex_min; rw [← hj₀]; exact hanti_le hge
  have hge' : a ≤ hd j := not_lt.mp (Nat.lt_wfRel.wf.not_lt_min S (show hd j ∈ S from ⟨j, rfl⟩))
  have heq : hd j = a := le_antisymm hle hge'
  refine ⟨tl j, ?_⟩
  have := hspec j
  rw [hjk, heq] at this; simpa [List.append_assoc] using this.symm
 let State := {pk : List ℕ × ℕ // ∀ k ≥ pk.2, pk.1 <+: c k}
 choose nextA nextK hnext using fun s : State => hstep s.1.1 s.1.2 s.2
 let chain : ℕ → State := fun m =>
  Nat.rec ⟨([], 0), fun _ _ => List.nil_prefix⟩
   (fun _ s => ⟨(s.1.1 ++ [nextA s], nextK s), hnext s⟩) m
 refine ⟨fun m => nextA (chain m), fun m => ?_⟩
 have hsp : seqPrefix (fun j => nextA (chain j)) m = (chain m).1.1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [seqPrefix, ih, chain]
 rw [hsp]; exact roTPC hT ((chain m).2 (chain m).1.2 le_rfl) (hcT _)

private lemma kbUFE (T : List ℕ → Bool) (src : Option (List ℕ)) :
 IsEvenChildTree (kbUnfoldFrom T src) := by
 have hsnoc : ∀ s u a, kbUnfoldFrom T s (u ++ [a]) = true →
  kbUnfoldFrom T s u = true ∧ a % 2 = 0 := by
  intro s u
  induction u generalizing s with
  | nil =>
   intro a h; simp only [List.nil_append, kbUnfoldFrom, Bool.and_eq_true, Nat.beq_eq] at h
   exact ⟨rfl, h.1⟩
  | cons b u ih =>
   intro a h; simp only [List.cons_append, kbUnfoldFrom, Bool.and_eq_true] at h ⊢
   cases hd : Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1 with
   | none => rw [hd] at h; exact absurd h.2 (by simp)
   | some dst =>
    simp only [hd, Bool.and_eq_true] at h ⊢
    rcases ih dst a h.2.2 with ⟨hu, ha⟩
    exact ⟨⟨h.1, h.2.1, hu⟩, ha⟩
 exact ⟨⟨rfl, fun u a h => (hsnoc src u a h).1⟩, fun u a h => (hsnoc src u a h).2⟩
private lemma kbUFA (T : List ℕ → Bool) :
 ∀ (src : Option (List ℕ)) (u : List ℕ), kbUnfoldFrom T src u = true →
  ∃ dst : Option (List ℕ), ∀ a : ℕ, (kbUnfoldFrom T src (u ++ [a]) = true ↔
    a % 2 = 0 ∧ ∃ w, Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
     some w ∧ kbGraphEdge T dst w = true)
 | src, [], _ => ⟨src, fun a => by
  simp only [List.nil_append, kbUnfoldFrom, Bool.and_eq_true, Nat.beq_eq]
  refine and_congr_right fun _ => ?_
  cases Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 <;> simp⟩
 | src, b :: u, h => by
  simp only [kbUnfoldFrom, Bool.and_eq_true] at h
  cases hd : Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1 with
  | none => rw [hd] at h; exact absurd h.2 (by simp)
  | some mid =>
   simp only [hd, Bool.and_eq_true] at h
   rcases kbUFA T mid u h.2.2 with ⟨dst, hdst⟩
   exact ⟨dst, fun a => by
    simp only [List.cons_append, kbUnfoldFrom, h.1, hd, h.2.1, Bool.true_and]
    exact hdst a⟩

/-- Exact `aleph_0`-replicated bisimulation dichotomy: for every rooted tree `T`, the two even-child
trees `kbLeftTree T` and `kbRightTree T` are isomorphic as rooted trees if and only if `T` has an
infinite branch. -/
theorem kbUnfold_iso_iff_hasInfiniteBranch {T : List ℕ → Bool} (hT : IsRootedTree T) :
    RootedTreesIso (kbLeftTree T) (kbRightTree T) ↔ HasInfiniteBranch T := by
 constructor
 · rintro ⟨ψ, hroot, hbij, hpref⟩
   let aInf : ℕ := 2 * Nat.pair (Encodable.encode (none : Option (List ℕ))) 0
   have hray : ∀ m : ℕ, kbRightTree T (List.replicate m aInf) = true := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
     have hm : aInf % 2 = 0 := by simp [aInf]
     have hd : aInf / 2 = Nat.pair (Encodable.encode (none : Option (List ℕ))) 0 := by simp [aInf]
     simp only [kbRightTree, List.replicate_succ, kbUnfoldFrom, hm, Nat.beq_refl, hd,
       Nat.unpair_pair, Encodable.encodek, kbGraphEdge, Bool.true_and]; exact ih
   have hpre : ∀ m : ℕ, ∃ u : List ℕ, kbLeftTree T u = true ∧
    ψ u = List.replicate m aInf := fun m => by
    rcases hbij.surjOn (hray m) with ⟨u, hu, hψu⟩; exact ⟨u, hu, hψu⟩
   choose u hu hψu using hpre
   have hupref : ∀ m : ℕ, u m <+: u (m + 1) := fun m =>
    (hpref (u m) (hu m) (u (m + 1)) (hu (m + 1))).mpr
     (by rw [hψu m, hψu (m + 1), List.replicate_succ']; exact List.prefix_append _ _)
   have hune : ∀ m : ℕ, u m ≠ u (m + 1) := fun m h => by
    have := congrArg (fun x => (ψ x).length) h
    rw [hψu m, hψu (m + 1), List.length_replicate, List.length_replicate] at this; omega
   have hulen : ∀ m : ℕ, m ≤ (u m).length := fun m => by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
     rcases hupref m with ⟨d, hd⟩
     cases d with
     | nil => rw [List.append_nil] at hd; exact absurd hd (hune m)
     | cons _ _ => rw [← hd, List.length_append]; simp; omega
   have hpath : ∀ (src : Option (List ℕ)) (σ : List ℕ),
    (∃ w, src = some w ∧ T w = true) → kbUnfoldFrom T src σ = true →
    ∀ k < σ.length, ∃ v₁ v₂ : List ℕ, T v₁ = true ∧ T v₂ = true ∧ kbLt v₂ v₁ = true ∧
     Encodable.decode (α := Option (List ℕ)) (((σ[k]?).getD 0) / 2).unpair.1 = some (some v₂) ∧
     (k = 0 → some v₁ = src) ∧
     (∀ j, k = j + 1 → Encodable.decode (α := Option (List ℕ)) (((σ[j]?).getD 0) / 2).unpair.1 =
       some (some v₁)) := by
    intro src σ
    induction σ generalizing src with
    | nil => intros _ _ k hk; simp at hk
    | cons a σ ih =>
     rintro ⟨w, rfl, hw⟩ hσ k hk; simp only [kbUnfoldFrom, Bool.and_eq_true] at hσ
     cases hd : Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 with
     | none => rw [hd] at hσ; exact absurd hσ.2 (by simp)
     | some dst =>
      simp only [hd, Bool.and_eq_true] at hσ
      cases dst with
      | none => simp [kbGraphEdge] at hσ
      | some w₂ =>
       simp only [kbGraphEdge, Bool.and_eq_true] at hσ
       cases k with
       | zero =>
        exact ⟨w, w₂, hw, hσ.2.1.1.2, hσ.2.1.2, by simpa using hd,
         fun _ => rfl, fun j hj => by omega⟩
       | succ j =>
        rcases ih (some w₂) ⟨w₂, rfl, hσ.2.1.1.2⟩ hσ.2.2 j
         (Nat.lt_of_succ_lt_succ hk) with
         ⟨v₁, v₂, hv₁, hv₂, hlt, hdv₂, hj0, hjp⟩
        refine ⟨v₁, v₂, hv₁, hv₂, hlt, by simpa using hdv₂, fun h => by omega, fun j' hj' => ?_⟩
        have hjj : j' = j := by omega
        rw [hjj]
        cases j with
        | zero =>
         have := Option.some.inj (hj0 rfl); subst this; simpa using hd
        | succ r => simpa using hjp r rfl
   have hag : ∀ {m₁ m₂ k : ℕ}, m₁ ≤ m₂ → k < (u m₁).length → (u m₁)[k]? = (u m₂)[k]? :=
    fun {m₁ m₂ k} hm hk => by
     have hp : u m₁ <+: u m₂ := by
      induction hm with
      | refl => exact List.prefix_rfl
      | @step r _ ih => exact ih.trans (hupref r)
     rcases hp with ⟨tl, htl⟩
     rw [← htl, List.getElem?_append_left hk]
   let decodeAt : ℕ → List ℕ := fun k =>
    match Encodable.decode (α := Option (List ℕ)) ((((u (k + 1))[k]?).getD 0) / 2).unpair.1 with
    | some (some w) => w
    | _ => []
   let chain : ℕ → List ℕ := fun k => match k with | 0 => [] | j + 1 => decodeAt j
   refine (kleene_brouwer_illFounded_iff hT).mpr ⟨chain, fun k => ?_, fun k => ?_⟩
   · cases k with
     | zero => exact hT.1
     | succ j =>
      rcases hpath (some []) (u (j + 1)) ⟨[], rfl, hT.1⟩ (hu (j + 1)) j
       (lt_of_lt_of_le (Nat.lt_succ_self j) (hulen (j + 1))) with
       ⟨_, v₂, _, hv₂, _, hdv₂, _, _⟩
      dsimp only [chain, decodeAt]; rw [hdv₂]; exact hv₂
   · cases k with
     | zero =>
      rcases hpath (some []) (u 1) ⟨[], rfl, hT.1⟩ (hu 1) 0
       (lt_of_lt_of_le Nat.zero_lt_one (hulen 1)) with
       ⟨v₁, v₂, _, _, hlt, hdv₂, h0, _⟩
      have hv₁ : v₁ = [] := Option.some.inj (h0 rfl)
      subst hv₁; dsimp only [chain, decodeAt]; rw [hdv₂]; exact hlt
     | succ j =>
      rcases hpath (some []) (u (j + 2)) ⟨[], rfl, hT.1⟩ (hu (j + 2)) (j + 1)
       (lt_of_lt_of_le (Nat.lt_succ_self _) (hulen (j + 2))) with
       ⟨v₁, v₂, _, _, hlt, hdv₂, _, hjp⟩
      have hdj := hjp j rfl
      rw [← hag (Nat.le_succ (j + 1)) (lt_of_lt_of_le (Nat.lt_succ_self j) (hulen (j + 1)))] at hdj
      dsimp only [chain, decodeAt]; rw [hdv₂, hdj]; exact hlt
 · intro hinf
   let Ill : Set (List ℕ) := {w | T w = true ∧
    ∃ c : ℕ → List ℕ, c 0 = w ∧ (∀ k, T (c k) = true) ∧ ∀ k, kbLt (c (k + 1)) (c k) = true}
   have hrootIll : ([] : List ℕ) ∈ Ill := by
    rcases hinf with ⟨g, hg⟩
    exact ⟨hT.1, fun k => seqPrefix g k, rfl, hg, fun k => kbLS (seqPrefix g k) (g k)⟩
   have hIll_next : ∀ w ∈ Ill, ∃ v ∈ Ill, kbLt v w = true := by
    rintro w ⟨_, c, rfl, hcT, hcd⟩
    exact ⟨c 1, ⟨hcT 1, fun k => c (k + 1), rfl, fun k => hcT (k + 1), fun k => hcd (k + 1)⟩,
     hcd 0⟩
   have hWf_lt_Ill : ∀ u ∈ Ill, ∀ w, T w = true → w ∉ Ill → kbLt w u = true := by
    intro u hu w hw hnw
    rcases kbLT1 w u with hlt | rfl | hgt
    · exact hlt
    · exact absurd hu hnw
    · rcases hu with ⟨_, c, rfl, hcT, hcd⟩
      refine absurd ⟨hw, fun k => match k with | 0 => w | j + 1 => c j, rfl,
       fun k => by cases k with | zero => exact hw | succ j => exact hcT j,
       fun k => by cases k with | zero => exact hgt | succ j => exact hcd j⟩ hnw
   let IllV : Set (Option (List ℕ)) := {v | match v with
    | none => True
    | some w => w ∈ Ill}
   let IllChild : Option (List ℕ) → Set ℕ := fun src =>
    {a | a % 2 = 0 ∧ ∃ dst ∈ IllV,
     Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 = some dst ∧
     kbGraphEdge T src dst = true}
   have hIllChild_inf : ∀ src ∈ IllV, (IllChild src).Infinite := by
    intro src hsrc
    have hex : ∃ dst ∈ IllV, kbGraphEdge T src dst = true := by
     cases src with
     | none => exact ⟨none, trivial, rfl⟩
     | some u =>
      rcases hIll_next u hsrc with ⟨v, hv, hlt⟩
      exact ⟨some v, hv, by simp [kbGraphEdge, hsrc.1, hv.1, hlt]⟩
    rcases hex with ⟨dst, hdst, hedge⟩
    refine Set.infinite_of_injective_forall_mem
     (f := fun mult => 2 * Nat.pair (Encodable.encode dst) mult)
     (fun m₁ m₂ h => by
      have hp : Nat.pair (Encodable.encode dst) m₁ = Nat.pair (Encodable.encode dst) m₂ := by
       dsimp only at h; omega
      simpa using congrArg (fun z => z.unpair.2) hp)
     fun mult => ⟨by omega, dst, hdst, ?_, hedge⟩
    have hd : 2 * Nat.pair (Encodable.encode dst) mult / 2 =
     Nat.pair (Encodable.encode dst) mult := by omega
    simp [hd]
   let Rel : Option (List ℕ) → Option (List ℕ) → Prop := fun s₁ s₂ =>
    (s₁ ∈ IllV ∧ s₂ ∈ IllV) ∨ (∃ w, T w = true ∧ w ∉ Ill ∧ s₁ = some w ∧ s₂ = some w)
   have hbijStep : ∀ s₁ s₂, Rel s₁ s₂ → ∃ β : ℕ ≃ ℕ, ∀ a : ℕ,
     ((∀ d₁, a % 2 = 0 → Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
      some d₁ → kbGraphEdge T s₁ d₁ = true →
      β a % 2 = 0 ∧ ∃ d₂, Encodable.decode (α := Option (List ℕ)) (β a / 2).unpair.1 =
       some d₂ ∧ kbGraphEdge T s₂ d₂ = true ∧ Rel d₁ d₂)) ∧
     ((β a % 2 = 0 ∧ ∃ d₂, Encodable.decode (α := Option (List ℕ)) (β a / 2).unpair.1 =
      some d₂ ∧ kbGraphEdge T s₂ d₂ = true) →
      a % 2 = 0 ∧ ∃ d₁, Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
       some d₁ ∧ kbGraphEdge T s₁ d₁ = true) := by
    intro s₁ s₂ hrel
    rcases hrel with ⟨hs₁, hs₂⟩ | ⟨w, hw, hnw, rfl, rfl⟩
    · rcases exINE (hIllChild_inf s₁ hs₁) with ⟨eI₁⟩
      rcases exINE (hIllChild_inf s₂ hs₂) with ⟨eI₂⟩
      let e : IllChild s₁ ≃ IllChild s₂ := eI₁.symm.trans eI₂
      have hdisj : ∀ a,
        a ∈ IllChild s₁ → a ∉ IllChild s₂ → a ∉ {b | b ∉ IllChild s₁ ∧ b ∉ IllChild s₂} :=
       fun _ h1 _ h2 => h2.1 h1
      have hcomp_eq : ∀ s ∈ IllV, ∀ a : ℕ,
       (a % 2 = 0 ∧ ∃ d, Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
        some d ∧ kbGraphEdge T s d = true) ↔
       a ∈ IllChild s ∨ (a % 2 = 0 ∧ ∃ w, T w = true ∧ w ∉ Ill ∧
        Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
         some (some w)) := by
       intro s hs a; constructor
       · rintro ⟨ha, d, hd, he⟩
         by_cases hdI : d ∈ IllV
         · exact Or.inl ⟨ha, d, hdI, hd, he⟩
         · right; refine ⟨ha, ?_⟩
           cases d with
           | none => exact absurd trivial hdI
           | some w =>
            have htw : T w = true := by
             cases s with
             | none => exact he
             | some u => simp only [kbGraphEdge, Bool.and_eq_true] at he; exact he.1.2
            exact ⟨w, htw, hdI, hd⟩
       · rintro (⟨ha, d, _, hd, he⟩ | ⟨ha, w, htw, hnw, hd⟩)
         · exact ⟨ha, d, hd, he⟩
         · refine ⟨ha, some w, hd, ?_⟩
           cases s with
           | none => exact htw
           | some u => simp [kbGraphEdge, hs.1, htw, hWf_lt_Ill u hs w htw hnw]
      have hnot1 : (IllChild s₁)ᶜ.Infinite := Set.infinite_of_injective_forall_mem
       (f := fun k => 2 * k + 1)
         (fun k₁ k₂ (h : 2 * k₁ + 1 = 2 * k₂ + 1) => by omega) fun k hk => by have := hk.1; omega
      let WfSet : Set ℕ := {a | a % 2 = 0 ∧ ∃ w, T w = true ∧ w ∉ Ill ∧
       Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 = some (some w)}
      let Rest : Option (List ℕ) → Set ℕ := fun s => (IllChild s ∪ WfSet)ᶜ
      have hdisjIW : ∀ s, Disjoint (IllChild s) WfSet := fun s => Set.disjoint_left.mpr
       fun a ⟨_, d, hdI, hd, _⟩ ⟨_, w, _, hnw, hdw⟩ => by
        have := Option.some.inj (hd.symm.trans hdw); subst this; exact hnw hdI
      have hRest_inf : ∀ s, (Rest s).Infinite := fun s =>
       Set.infinite_of_injective_forall_mem (f :=
         fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
        fun k hk => by rcases hk with hk | hk <;> (have := hk.1; omega)
      rcases exINE (hRest_inf s₁) with ⟨eR₁⟩
      rcases exINE (hRest_inf s₂) with ⟨eR₂⟩
      let eR : Rest s₁ ≃ Rest s₂ := eR₁.symm.trans eR₂
      have htot : ∀ a : ℕ, ∃ b : ℕ, (∀ h : a ∈ IllChild s₁, b = (e ⟨a, h⟩).1) ∧
       (∀ _ : a ∈ WfSet, b = a) ∧
       (∀ h : a ∈ Rest s₁, b = (eR ⟨a, h⟩).1) := fun a => by
       by_cases h1 : a ∈ IllChild s₁
       · exact ⟨(e ⟨a, h1⟩).1, fun _ => rfl,
          fun h2 => absurd h2 (Set.disjoint_left.mp (hdisjIW s₁) h1),
          fun h3 => absurd (Or.inl h1) h3⟩
       · by_cases h2 : a ∈ WfSet
         · exact ⟨a, fun h => absurd h h1, fun _ => rfl, fun h3 => absurd (Or.inr h2) h3⟩
         · have h3 : a ∈ Rest s₁ := fun h => h.elim h1 h2
           exact ⟨(eR ⟨a, h3⟩).1, fun h => absurd h h1, fun h => absurd h h2, fun _ => rfl⟩
      choose f hf using htot
      have hf_bij : Function.Bijective f := by
       have hcat : ∀ s a, a ∈ IllChild s ∨ a ∈ WfSet ∨ a ∈ Rest s := fun s a => by
        by_cases h1 : a ∈ IllChild s; · exact Or.inl h1
        by_cases h2 : a ∈ WfSet; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr fun h => h.elim h1 h2)
       refine ⟨fun a₁ a₂ heq => ?_, fun b => ?_⟩
       · rcases hcat s₁ a₁ with h1 | h1 | h1 <;> rcases hcat s₁ a₂ with h2 | h2 | h2
         · rw [(hf a₁).1 h1, (hf a₂).1 h2] at heq
           exact congrArg Subtype.val (e.injective (Subtype.ext heq))
         · rw [(hf a₁).1 h1, (hf a₂).2.1 h2] at heq
           exact absurd (heq ▸ (e ⟨a₁, h1⟩).2) (Set.disjoint_right.mp (hdisjIW s₂) h2)
         · rw [(hf a₁).1 h1, (hf a₂).2.2 h2] at heq
           exact absurd (Or.inl (heq ▸ (e ⟨a₁, h1⟩).2)) (eR ⟨a₂, h2⟩).2
         · rw [(hf a₁).2.1 h1, (hf a₂).1 h2] at heq
           exact absurd (heq.symm ▸ (e ⟨a₂, h2⟩).2) (Set.disjoint_right.mp (hdisjIW s₂) h1)
         · rwa [(hf a₁).2.1 h1, (hf a₂).2.1 h2] at heq
         · rw [(hf a₁).2.1 h1, (hf a₂).2.2 h2] at heq
           exact absurd (Or.inr (heq ▸ h1)) (eR ⟨a₂, h2⟩).2
         · rw [(hf a₁).2.2 h1, (hf a₂).1 h2] at heq
           exact absurd (Or.inl (heq.symm ▸ (e ⟨a₂, h2⟩).2)) (eR ⟨a₁, h1⟩).2
         · rw [(hf a₁).2.2 h1, (hf a₂).2.1 h2] at heq
           exact absurd (Or.inr (heq.symm ▸ h2)) (eR ⟨a₁, h1⟩).2
         · rw [(hf a₁).2.2 h1, (hf a₂).2.2 h2] at heq
           exact congrArg Subtype.val (eR.injective (Subtype.ext heq))
       · rcases hcat s₂ b with hb | hb | hb
         · let a := e.symm ⟨b, hb⟩
           exact ⟨a.1, by rw [(hf a.1).1 a.2]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩
         · exact ⟨b, (hf b).2.1 hb⟩
         · let a := eR.symm ⟨b, hb⟩
           exact ⟨a.1, by rw [(hf a.1).2.2 a.2]; exact congrArg Subtype.val (eR.apply_symm_apply _)⟩
      refine ⟨Equiv.ofBijective f hf_bij, fun a => ⟨?_, ?_⟩⟩
      · intro d₁ ha0 hd₁ he₁
        have ha : a % 2 = 0 ∧ ∃ d, Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
         some d ∧ kbGraphEdge T s₁ d = true := ⟨ha0, d₁, hd₁, he₁⟩
        change f a % 2 = 0 ∧ _
        rcases (hcomp_eq s₁ hs₁ a).mp ha with hI | hW
        · have hfa_eq : (Equiv.ofBijective f hf_bij) a = f a := rfl
          rw [hfa_eq, (hf a).1 hI]
          rcases (e ⟨a, hI⟩).2 with ⟨hb2, d₂, hd₂I, hd₂, he₂⟩
          rcases hI with ⟨_, d₁', hd₁I, hd₁', _⟩
          have hdd : d₁ = d₁' := Option.some.inj (hd₁.symm.trans hd₁')
          exact ⟨hb2, d₂, hd₂, he₂, Or.inl ⟨hdd ▸ hd₁I, hd₂I⟩⟩
        · change a ∈ WfSet at hW
          have hfa_eq : (Equiv.ofBijective f hf_bij) a = f a := rfl
          rw [hfa_eq, (hf a).2.1 hW]
          rcases hW with ⟨ha2, w, htw, hnw, hdw⟩
          rcases (hcomp_eq s₂ hs₂ a).mpr (Or.inr ⟨ha2, w, htw, hnw, hdw⟩) with ⟨_, d₂, hd₂, he₂⟩
          have hd1w : d₁ = some w := Option.some.inj (hd₁.symm.trans hdw)
          have hd2w : d₂ = some w := Option.some.inj (hd₂.symm.trans hdw)
          exact ⟨ha2, d₂, hd₂, he₂, Or.inr ⟨w, htw, hnw, hd1w, hd2w⟩⟩
      · intro hfa; change f a % 2 = 0 ∧ _ at hfa
        rcases (hcomp_eq s₂ hs₂ (f a)).mp hfa with hI | hW
        · by_cases ha1 : a ∈ IllChild s₁
          · exact (hcomp_eq s₁ hs₁ a).mpr (Or.inl ha1)
          · by_cases ha2 : a ∈ WfSet
            · rw [(hf a).2.1 ha2] at hI; exact absurd ha2 (Set.disjoint_left.mp (hdisjIW s₂) hI)
            · have ha3 : a ∈ Rest s₁ := fun h => h.elim ha1 ha2
              rw [(hf a).2.2 ha3] at hI; exact absurd (Or.inl hI) (eR ⟨a, ha3⟩).2
        · change f a ∈ WfSet at hW
          by_cases ha1 : a ∈ IllChild s₁
          · rw [(hf a).1 ha1] at hW
            exact absurd hW (Set.disjoint_left.mp (hdisjIW s₂) (e ⟨a, ha1⟩).2)
          · by_cases ha2 : a ∈ WfSet
            · exact (hcomp_eq s₁ hs₁ a).mpr (Or.inr ha2)
            · have ha3 : a ∈ Rest s₁ := fun h => h.elim ha1 ha2
              rw [(hf a).2.2 ha3] at hW; exact absurd (Or.inr hW) (eR ⟨a, ha3⟩).2
    · refine ⟨Equiv.refl ℕ, fun a => ⟨fun d ha hd he => ⟨ha, d, hd, he, ?_⟩, id⟩⟩
      cases d with
      | none => simp [kbGraphEdge] at he
      | some v =>
       simp only [kbGraphEdge, Bool.and_eq_true] at he
       have hnv : v ∉ Ill := fun hv => by
        have := hWf_lt_Ill v hv w hw hnw
        have := kbLT he.2 this
        rw [kbLI] at this; cases this
       exact Or.inr ⟨v, he.1.2, hnv, rfl, rfl⟩
   choose stepEquiv hstepEquiv using fun (p : {q : Option (List ℕ) × Option (List ℕ) //
    Rel q.1 q.2}) => hbijStep p.1.1 p.1.2 p.2
   let lastVert : Option (List ℕ) → List ℕ → Option (List ℕ) := fun s u =>
    u.foldl (fun cur a =>
     (Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1).getD cur) s
   have hlast_spec : ∀ s u, kbUnfoldFrom T s u = true → ∀ a, (kbUnfoldFrom T s (u ++ [a]) = true ↔
     a % 2 = 0 ∧ ∃ d, Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 =
      some d ∧ kbGraphEdge T (lastVert s u) d = true) := by
    intro s u
    induction u generalizing s with
    | nil =>
     intro _ a
     simp only [List.nil_append, lastVert, List.foldl_nil, kbUnfoldFrom, Bool.and_eq_true,
      Nat.beq_eq]
     refine and_congr_right fun _ => ?_
     cases Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 <;> simp
    | cons b u ih =>
     intro h a; simp only [kbUnfoldFrom, Bool.and_eq_true] at h
     cases hd : Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1 with
     | none => rw [hd] at h; exact absurd h.2 (by simp)
     | some mid =>
      simp only [hd, Bool.and_eq_true] at h
      simp only [List.cons_append, lastVert, List.foldl_cons, hd, Option.getD_some,
       kbUnfoldFrom, h.1, h.2.1, Bool.true_and]
      exact ih mid h.2.2 a
   let αTot : List ℕ → ℕ ≃ ℕ := fun u =>
    let rec mapU : List ℕ → List ℕ
     | [] => []
     | list => (List.range list.length).foldl (fun acc i =>
      let s₁ := lastVert (some []) (list.take i)
      let s₂ := lastVert none acc
      acc ++ [0]) []
    Equiv.refl ℕ
   clear αTot
   have hstepTot : ∀ s₁ s₂ : Option (List ℕ), ∃ β : ℕ ≃ ℕ,
    ∀ h : Rel s₁ s₂, β = stepEquiv ⟨(s₁, s₂), h⟩ := fun s₁ s₂ => by
    by_cases h : Rel s₁ s₂
    · exact ⟨stepEquiv ⟨(s₁, s₂), h⟩, fun _ => rfl⟩
    · exact ⟨Equiv.refl ℕ, fun h' => absurd h' h⟩
   choose βTot hβTot using hstepTot
   let ψ : List ℕ → List ℕ := fun u =>
    (u.foldl (fun (acc : List ℕ × Option (List ℕ) × Option (List ℕ)) a =>
     let b := βTot acc.2.1 acc.2.2 a
     let d₁ := (Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1).getD acc.2.1
     let d₂ := (Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1).getD acc.2.2
     (acc.1 ++ [b], d₁, d₂)) ([], some [], none)).1
   let φInv : List ℕ → List ℕ := fun v =>
    (v.foldl (fun (acc : List ℕ × Option (List ℕ) × Option (List ℕ)) b =>
     let a := (βTot acc.2.1 acc.2.2).symm b
     let d₁ := (Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1).getD acc.2.1
     let d₂ := (Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1).getD acc.2.2
     (acc.1 ++ [a], d₁, d₂)) ([], some [], none)).1
   have hψ_state : ∀ u : List ℕ,
    let st := u.foldl (fun (acc : List ℕ × Option (List ℕ) × Option (List ℕ)) a =>
     let b := βTot acc.2.1 acc.2.2 a
     (acc.1 ++ [b], (Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1).getD acc.2.1,
      (Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1).getD acc.2.2))
     ([], some [], none)
    st.2.1 = lastVert (some []) u ∧ st.2.2 = lastVert none st.1 := fun u => by
    induction u using List.reverseRecOn with
    | nil => exact ⟨rfl, rfl⟩
    | append_singleton u a ih =>
     simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lastVert] at ih ⊢
     rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
   have hψ_snoc : ∀ u a, ψ (u ++ [a]) =
    ψ u ++ [βTot (lastVert (some []) u) (lastVert none (ψ u)) a] := fun u a => by
    have hs := hψ_state u
    simp only [ψ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [hs.1, hs.2]
   have hφ_state : ∀ v : List ℕ,
    let st := v.foldl (fun (acc : List ℕ × Option (List ℕ) × Option (List ℕ)) b =>
     let a := (βTot acc.2.1 acc.2.2).symm b
     (acc.1 ++ [a], (Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1).getD acc.2.1,
      (Encodable.decode (α := Option (List ℕ)) (b / 2).unpair.1).getD acc.2.2))
     ([], some [], none)
    st.2.1 = lastVert (some []) st.1 ∧ st.2.2 = lastVert none v := fun v => by
    induction v using List.reverseRecOn with
    | nil => exact ⟨rfl, rfl⟩
    | append_singleton v b ih =>
     simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lastVert] at ih ⊢
     rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
   have hφ_snoc : ∀ v b, φInv (v ++ [b]) =
    φInv v ++ [(βTot (lastVert (some []) (φInv v)) (lastVert none v)).symm b] :=
    fun v b => by
     have hs := hφ_state v
     simp only [φInv, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [hs.1, hs.2]
   have hlinv : ∀ u, φInv (ψ u) = u := fun u => by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u a ih => rw [hψ_snoc, hφ_snoc, ih, Equiv.symm_apply_apply]
   have hrinv : ∀ v, ψ (φInv v) = v := fun v => by
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b ih => rw [hφ_snoc, hψ_snoc, ih, Equiv.apply_symm_apply]
   have hψ_mem : ∀ u, kbLeftTree T u = true → kbRightTree T (ψ u) = true ∧
    Rel (lastVert (some []) u) (lastVert none (ψ u)) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, Or.inl ⟨hrootIll, trivial⟩⟩
    | append_singleton u a ih =>
     intro hua
     have hu : kbLeftTree T u = true := (kbUFE T (some [])).1.2 u a hua
     rcases ih hu with ⟨hψu, hrel⟩
     have ha := (hlast_spec (some []) u hu a).mp hua
     have hsp := (hstepEquiv ⟨(_, _), hrel⟩ a).1
     rw [← hβTot _ _ hrel] at hsp
     rcases ha with ⟨ha0, d₁, hd₁, he₁⟩
     rcases hsp d₁ ha0 hd₁ he₁ with ⟨hb2, d₂, hd₂, he₂, hrel'⟩
     rw [hψ_snoc]
     refine ⟨(hlast_spec none (ψ u) hψu _).mpr ⟨hb2, d₂, hd₂, he₂⟩, ?_⟩
     have hlv : ∀ (s : Option (List ℕ)) (w : List ℕ) (x : ℕ) (d : Option (List ℕ)),
      Encodable.decode (α := Option (List ℕ)) (x / 2).unpair.1 = some d →
      lastVert s (w ++ [x]) = d := fun s w x d hx => by
      simp only [lastVert, List.foldl_append, List.foldl_cons, List.foldl_nil]; rw [hx]; rfl
     rw [hlv _ _ _ _ hd₁, hlv _ _ _ _ hd₂]; exact hrel'
   have hφ_mem : ∀ v, kbRightTree T v = true → kbLeftTree T (φInv v) = true := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton v b ih =>
     intro hvb
     have hv : kbRightTree T v = true := (kbUFE T none).1.2 v b hvb
     have hu : kbLeftTree T (φInv v) = true := ih hv
     rcases hψ_mem (φInv v) hu with ⟨_, hrel⟩
     rw [hrinv v] at hrel
     set a := (βTot (lastVert (some []) (φInv v)) (lastVert none v)).symm b
     have hb := (hlast_spec none v hv b).mp hvb
     have hsp := (hstepEquiv ⟨(_, _), hrel⟩ a).2
     rw [← hβTot _ _ hrel, Equiv.apply_symm_apply] at hsp; rw [hφ_snoc]
     exact (hlast_spec (some []) (φInv v) hu a).mpr (hsp hb)
   have hpref_ψ : ∀ u₁ u₂, u₁ <+: u₂ → ψ u₁ <+: ψ u₂ := by
    rintro u₁ _ ⟨d, rfl⟩
    induction d using List.reverseRecOn with
    | nil => simp
    | append_singleton d a ih =>
     rw [← List.append_assoc, hψ_snoc]; exact ih.trans (List.prefix_append _ _)
   have hpref_φ : ∀ v₁ v₂, v₁ <+: v₂ → φInv v₁ <+: φInv v₂ := by
    rintro v₁ _ ⟨d, rfl⟩
    induction d using List.reverseRecOn with
    | nil => simp
    | append_singleton d b ih =>
     rw [← List.append_assoc, hφ_snoc]; exact ih.trans (List.prefix_append _ _)
   exact ⟨ψ, rfl, ⟨fun u hu => (hψ_mem u hu).1,
     fun u₁ _ u₂ _ h => by rw [← hlinv u₁, ← hlinv u₂, h],
     fun v hv => ⟨φInv v, hφ_mem v hv, hrinv v⟩⟩,
    fun u _ v _ => ⟨hpref_ψ u v, fun h => by rw [← hlinv u, ← hlinv v]; exact hpref_φ _ _ h⟩⟩

private lemma prPT :
 Primrec (fun bs : List Bool => parseTransitAux bs [] 0 0) := by
 let St := Option ((List ℕ × ℕ) × ℕ) × ((List ℕ × ℕ) × ℕ)
 let step : St × Bool → St := fun sb =>
  match sb.1.1 with
  | some res => (some res, sb.1.2)
  | none =>
   let acc := sb.1.2.1.1
   let run := sb.1.2.1.2
   let pos := sb.1.2.2
   if sb.2 = true then
    if Nat.beq (run % 2) 0 then
     (none, ((acc ++ [run / 2], 0), pos + 1))
    else
     (some ((acc, run / 2), pos + 1), sb.1.2)
   else
    (none, ((acc, run + 1), pos + 1))
 have hstep : Primrec step := by
  have hst2 : Primrec (fun sb : St × Bool => sb.1.2) := Primrec.snd.comp Primrec.fst
  have hacc := Primrec.fst.comp (Primrec.fst.comp hst2)
  have hrun := Primrec.snd.comp (Primrec.fst.comp hst2)
  have hpos1 := Primrec.succ.comp (Primrec.snd.comp hst2)
  have hnone : Primrec (fun _ : St × Bool => (none : Option ((List ℕ × ℕ) × ℕ))) :=
   Primrec.const none
  have heven := prNB.comp (Primrec.nat_mod.comp hrun (Primrec.const 2)) (Primrec.const 0)
  have hhalf := Primrec.nat_div.comp hrun (Primrec.const 2)
  have hbr := prI Primrec.snd (prI heven (Primrec.pair hnone (Primrec.pair (Primrec.pair
     (Primrec.list_append.comp hacc (Primrec.list_cons.comp hhalf (Primrec.const [])))
     (Primrec.const 0)) hpos1))
    (Primrec.pair (Primrec.option_some.comp (Primrec.pair (Primrec.pair hacc hhalf) hpos1)) hst2))
   (Primrec.pair hnone (Primrec.pair (Primrec.pair hacc (Primrec.succ.comp hrun)) hpos1))
  exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) hbr
   (Primrec.pair (Primrec.option_some.comp Primrec.snd) (hst2.comp Primrec.fst)).to₂).of_eq
   fun sb => by rcases sb with ⟨⟨o, st⟩, b⟩; cases o <;> rfl
 have hfold : Primrec (fun bs : List Bool =>
  (bs.foldl (fun s b => step (s, b)) (none, (([], 0), 0))).1) :=
  Primrec.fst.comp (Primrec.list_foldl Primrec.id (Primrec.const ((none, (([], 0), 0)) : St))
   (hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂)
 refine hfold.of_eq fun bs => ?_
 have hconst : ∀ (res : (List ℕ × ℕ) × ℕ) (st : (List ℕ × ℕ) × ℕ) (l : List Bool),
  (l.foldl (fun s b => step (s, b)) (some res, st)).1 = some res := by
  intro res st l; induction l with
  | nil => rfl
  | cons _ _ ih => exact ih
 suffices h : ∀ (l : List Bool) (acc : List ℕ) (run pos : ℕ),
  (l.foldl (fun s b => step (s, b)) (none, ((acc, run), pos))).1 =
   parseTransitAux l acc run pos from h bs [] 0 0
 intro l; induction l with
 | nil => intros; rfl
 | cons b l ih =>
  intro acc run pos
  cases b
  · exact ih acc (run + 1) (pos + 1)
  · dsimp only [List.foldl_cons, step, parseTransitAux, ↓reduceIte]
    cases hc : Nat.beq (run % 2) 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hconst _ _ l
    · simp only [↓reduceIte]; exact ih (acc ++ [run / 2]) 0 (pos + 1)
private lemma prTP : Primrec₂ transitPrefix := by
 have hrepF : Primrec (fun m : ℕ => List.replicate m false) :=
  (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun m => by simp
 have hcw : Primrec treeCodeWord := (Primrec.list_foldl Primrec.id (Primrec.const ([] : List Bool))
   (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_append.comp
     (hrepF.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
     (Primrec.const [true]))).to₂).of_eq fun u => by
   induction u using List.reverseRecOn with
   | nil => rfl
   | append_singleton u a ih => simp [trCWA, treeCodeWord, ← ih]
 exact (Primrec.list_append.comp (hcw.comp Primrec.fst) (Primrec.list_append.comp
   (hrepF.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
   (Primrec.const [true]))).of_eq fun _ => by simp [transitPrefix, List.append_assoc]

/-- Uniform effective realizability of `treeHomeo`: for every computable family of predicates `S
: Nat x List Nat -> Bool`, there is an injective primitive recursive index map `idx : Nat -> Nat`
such that `decodeOracle (idx n)` defines the Cantor homeomorphism `treeHomeo (fun u => S (n, u))`
for every `n : Nat`. -/
theorem uniform_oracleCode_for_treeHomeo {S : ℕ × List ℕ → Bool} (hS : Computable S) :
    ∃ idx : ℕ → ℕ, Primrec idx ∧ Function.Injective idx ∧
      ∀ n : ℕ, DefinesCantorHomeo (decodeOracle (idx n)) (treeHomeo (fun u => S (n, u))) := by
 have hstepC : Computable (fun q : ℕ × (List ℕ × ℕ) =>
  transitStepFwd (fun u => S (q.1, u)) q.2.1 q.2.2) := by
  let Q := ℕ × (List ℕ × ℕ)
  have hn : Computable (fun q : Q => q.1) := Computable.fst
  have hτ : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hj : Computable (fun q : Q => q.2.2) := Computable.snd.comp Computable.snd
  have hid := Computable.snd (α := ℕ) (β := List ℕ × ℕ)
  have hhalf := Primrec.nat_div.to_comp.comp hj (Computable.const 2)
  have hoddCons : Computable (fun s : Q × (ℕ × List ℕ) =>
   if S (s.1.1, s.1.2.1) then
    match s.1.2.2 / 2 with
    | 0 => (s.2.2.reverse, 2 * Nat.pair s.2.1 0)
    | m + 1 => (s.1.2.1, 2 * m + 1)
   else (s.1.2.1, s.1.2.2)) :=
   comp_if (hS.comp (Computable.pair (hn.comp Computable.fst) (hτ.comp Computable.fst)))
    ((Computable.nat_casesOn (hhalf.comp Computable.fst)
     (Computable.pair (Primrec.list_reverse.to_comp.comp (Computable.snd.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
       (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 0))))
     (Computable.pair ((hτ.comp Computable.fst).comp Computable.fst) (Primrec.succ.to_comp.comp
       (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))).to₂).of_eq fun s =>
         by cases s.1.2.2 / 2 <;> rfl)
    (hid.comp Computable.fst)
  have hoddB := coLCO (Primrec.list_reverse.to_comp.comp hτ) hid hoddCons.to₂
  have hp1 := (Primrec.fst.comp Primrec.unpair).to_comp.comp hhalf
  have hp2 := (Primrec.snd.comp Primrec.unpair).to_comp.comp hhalf
  have hevenB := comp_if (hS.comp (Computable.pair hn (Primrec.list_append.to_comp.comp hτ
    (Primrec.list_cons.to_comp.comp hp1 (Computable.const [])))))
   (Computable.pair hτ (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec₂.natPair.to_comp.comp hp1 (Primrec.succ.to_comp.comp hp2))))
   hid
  exact comp_if (prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hj (Computable.const 2)) (Computable.const 1))
   (hoddB.of_eq fun a => by cases a.2.1.reverse <;> rfl) hevenB
 let outFn : ℕ → ℕ := fun arg =>
  let n := arg.unpair.1
  let k := arg.unpair.2.unpair.1
  let pref : List Bool := (Encodable.decode (α := List Bool) arg.unpair.2.unpair.2).getD []
  let bit : Bool :=
   match parseTransitAux pref [] 0 0 with
   | none => (pref[k]?).getD false
   | some ((τ, j), off) =>
    let nxt := transitStepFwd (fun u => S (n, u)) τ j
    let w := transitPrefix nxt.1 nxt.2
    match w[k]? with
    | some b => b
    | none => (pref[off + (k - w.length)]?).getD false
  cond bit 2 1
 have houtC : Computable outFn := by
  have hn := (Primrec.fst.comp Primrec.unpair).to_comp
  have hk := ((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).to_comp
  have hpr : Computable (fun arg : ℕ =>
   (Encodable.decode (α := List Bool) arg.unpair.2.unpair.2).getD []) :=
   Computable.option_getD (Primrec.decode.to_comp.comp
     ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).to_comp)
    (Computable.const [])
  have hnxt : Computable (fun s : ℕ × ((List ℕ × ℕ) × ℕ) =>
   transitStepFwd (fun u => S (s.1.unpair.1, u)) s.2.1.1 s.2.1.2) :=
   (hstepC.comp (Computable.pair (hn.comp Computable.fst) (Computable.fst.comp
     Computable.snd))).of_eq fun _ => rfl
  have hw := prTP.to_comp.comp (Computable.fst.comp hnxt) (Computable.snd.comp hnxt)
  have hidx2 := Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
   (Primrec.nat_sub.to_comp.comp (hk.comp Computable.fst) (Primrec.list_length.to_comp.comp hw))
  have hsomeB := Computable.option_casesOn
   (Primrec.list_getElem?.to_comp.comp hw (hk.comp Computable.fst))
   (Computable.option_getD (Primrec.list_getElem?.to_comp.comp (hpr.comp Computable.fst) hidx2)
    (Computable.const false))
   Computable.snd.to₂
  have hbit := Computable.option_casesOn (prPT.to_comp.comp hpr)
   (Computable.option_getD (Primrec.list_getElem?.to_comp.comp hpr hk) (Computable.const false))
   hsomeB.to₂
  exact (Computable.cond hbit (Computable.const 2) (Computable.const 1)).of_eq fun arg => by
   dsimp only [outFn]
   cases parseTransitAux ((Encodable.decode (α := List Bool)
    arg.unpair.2.unpair.2).getD []) [] 0 0 with
   | none => rfl
   | some v =>
    rcases v with ⟨⟨τ, j⟩, off⟩
    dsimp only
    cases (transitPrefix (transitStepFwd (fun u => S (arg.unpair.1, u)) τ j).1
     (transitStepFwd (fun u => S (arg.unpair.1, u)) τ j).2)[arg.unpair.2.unpair.1]? <;> rfl
 rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp houtC.partrec) with ⟨cOut, hcOut⟩
 rcases exRBP with ⟨cPref, hcPref⟩
 let add5 : OracleCode := .comp .succ (.comp .succ (.comp .succ (.comp .succ .succ)))
 let argCode : OracleCode := .pair orI (.comp cPref add5)
 let mach : ℕ → OracleCode := fun n => .comp (emPC (cOut.curry n)) argCode
 let idx : ℕ → ℕ := fun n => encodeOracle (mach n)
 have hcurP : Primrec (fun n : ℕ => encodeOracle (emPC (cOut.curry n))) := prEEP.comp
   (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cOut) Primrec.id)
 have hidxP : Primrec idx := (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp hcurP (Primrec.const (encodeOracle argCode))))
   (Primrec.const 6)).of_eq fun n => rfl
 have hidxInj : Function.Injective idx := fun n₁ n₂ h => by
  have hm := enOI h
  simp only [mach, OracleCode.comp.injEq, and_true] at hm
  exact (Nat.Partrec.Code.curry_inj (emPCI hm)).2
 refine ⟨idx, hidxP, hidxInj, fun n x k => ?_⟩
 have hemit : ∀ m, cond (treeHomeo (fun u => S (n, u)) x m) 2 1 ∈ evalOracle x (mach n) m :=
  fun m => by
   have ha5 : evalOracle x add5 m = Part.some (m + 5) := by simp [add5, evalOracle]
   have hp5 : evalOracle x cPref (m + 5) = Part.some (Encodable.encode (boolPrefix x (m + 5))) :=
    Part.eq_some_iff.mpr (hcPref x (m + 5))
   have hev : evalOracle x (mach n) m = Part.some
    (outFn (Nat.pair n (Nat.pair m (Encodable.encode (boolPrefix x (m + 5)))))) := by
    simp [mach, argCode, evalOracle, evOEP, Nat.Partrec.Code.eval_curry,
     hcOut, evOI, ha5, hp5, Seq.seq, Part.map_eq_map, pfSB]
   rw [hev, Part.mem_some_iff]
   simp only [outFn, Nat.unpair_pair, Encodable.encodek, Option.getD_some]; congr 1
   change treeHomeoMap (fun u => S (n, u)) x m = _
   unfold treeHomeoMap
   cases hp : parseTransitAux (boolPrefix x (m + 5)) [] 0 0 with
   | none => rw [boPGE? x (by omega)]; rfl
   | some val =>
    rcases val with ⟨⟨τ, j⟩, off⟩
    rcases paTS hp with ⟨hoff, _, _⟩
    simp only [prependBits]
    set w := transitPrefix (transitStepFwd (fun u => S (n, u)) τ j).1
     (transitStepFwd (fun u => S (n, u)) τ j).2
    cases hw : w[m]? with
    | some b => rfl
    | none =>
     have hge : w.length ≤ m := List.getElem?_eq_none_iff.mp hw
     have hbd : (transitPrefix τ j).length ≤ w.length + 4 := trSFL (fun u => S (n, u)) τ j
     rw [boPGE? x (show off + (m - w.length) < m + 5 by omega)]; rfl
 have hself : ∀ m, IsNthEmission (mach n) x m m :=
  isNEE fun s => ⟨treeHomeo (fun u => S (n, u)) x s, hemit s⟩
 simp only [idx, decodeOracle_encodeOracle_bijection.1]
 exact ⟨k, hself k, fun s hs => isNEA (hself k) s (Nat.lt_succ_of_lt hs), hemit k⟩

private lemma coKU (T : ℕ × List ℕ → Bool) (hT : Computable T) (src : Option (List ℕ)) :
 Computable (fun p : ℕ × List ℕ => kbUnfoldFrom (fun u => T (p.1, u)) src p.2) := by
 have hedge : Computable (fun q : ℕ × (Option (List ℕ) × Option (List ℕ)) =>
  kbGraphEdge (fun u => T (q.1, u)) q.2.1 q.2.2) := by
  let Q := ℕ × (Option (List ℕ) × Option (List ℕ))
  exact (Computable.option_casesOn (Computable.fst.comp (Computable.snd : Computable (Prod.snd : Q →
    _)))
   (Computable.option_casesOn (Computable.snd.comp Computable.snd) (Computable.const true)
    (hT.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂)
   (Computable.option_casesOn (Computable.snd.comp (Computable.snd.comp Computable.fst))
    (Computable.const false)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (hT.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
       (Computable.snd.comp Computable.fst)))
      (hT.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
       Computable.snd)))
     (prKL.to_comp.comp Computable.snd
      (Computable.snd.comp Computable.fst))).to₂).to₂).of_eq fun q => by
   rcases q with ⟨n, o₁, o₂⟩; cases o₁ <;> cases o₂ <;> rfl
 let step : ℕ → Option (Option (List ℕ)) → ℕ → Option (Option (List ℕ)) := fun n st a =>
  st.bind fun cur =>
   if Nat.beq (a % 2) 0 then
    match Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 with
    | none => none
    | some dst =>
     if kbGraphEdge (fun u => T (n, u)) cur dst then some dst else none
   else none
 have hfold : Computable (fun p : ℕ × List ℕ =>
  (p.2.foldl (step p.1) (some src)).isSome) := by
  let S := (ℕ × List ℕ) × (Option (Option (List ℕ)) × ℕ)
  have hn : Computable (fun s : S => s.1.1) := Computable.fst.comp Computable.fst
  have hst : Computable (fun s : S => s.2.1) := Computable.fst.comp Computable.snd
  have ha : Computable (fun s : S => s.2.2) := Computable.snd.comp Computable.snd
  have hdec : Computable (fun s : S × Option (List ℕ) =>
   Encodable.decode (α := Option (List ℕ)) (s.1.2.2 / 2).unpair.1) :=
   Primrec.decode.to_comp.comp ((Primrec.fst.comp Primrec.unpair).to_comp.comp
    (Primrec.nat_div.to_comp.comp (ha.comp Computable.fst) (Computable.const 2)))
  have hinner := comp_if (prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp (ha.comp Computable.fst) (Computable.const 2))
    (Computable.const 0))
   (Computable.option_casesOn hdec (Computable.const none)
    (comp_if (hedge.comp (Computable.pair ((hn.comp Computable.fst).comp Computable.fst)
     (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))
     (Primrec.option_some.to_comp.comp Computable.snd)
     (Computable.const none)).to₂)
   (Computable.const none)
  exact Primrec.option_isSome.to_comp.comp
   (coLF (Computable.snd (α := ℕ) (β := List ℕ)) (Computable.const (some src))
    ((Computable.option_bind hst hinner.to₂).of_eq (g :=
      fun s : S => step s.1.1 s.2.1 s.2.2) fun s => by
     rcases s with ⟨⟨n, _⟩, st, a⟩
     cases st with
     | none => rfl
     | some cur =>
      dsimp only [step, Option.bind]
      cases Nat.beq (a % 2) 0
      · rfl
      · cases Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 <;> rfl).to₂)
 refine hfold.of_eq fun p => ?_
 have hnone : ∀ (l : List ℕ), l.foldl (step p.1) none = none := fun l => by
  induction l with | nil => rfl | cons _ _ ih => exact ih
 suffices h : ∀ (l : List ℕ) (s : Option (List ℕ)),
  (l.foldl (step p.1) (some s)).isSome = kbUnfoldFrom (fun u => T (p.1, u)) s l from
  h p.2 src
 intro l; induction l with
 | nil => intros; rfl
 | cons a l ih =>
  intro s; rw [List.foldl_cons]; unfold kbUnfoldFrom
  have hs0 : step p.1 (some s) a =
   if Nat.beq (a % 2) 0 = true then
    match Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 with
    | none => none
    | some dst => if kbGraphEdge (fun u => T (p.1, u)) s dst = true
     then some dst else none
   else none := rfl
  rw [hs0]
  cases Nat.beq (a % 2) 0
  · simp [hnone]
  · simp only [↓reduceIte, Bool.true_and]
    cases Encodable.decode (α := Option (List ℕ)) (a / 2).unpair.1 with
    | none => simp [hnone]
    | some dst =>
     dsimp only
     cases kbGraphEdge (fun u => T (p.1, u)) s dst
     · rw [if_neg Bool.false_ne_true, hnone]; rfl
     · rw [if_pos rfl, ih dst]; rfl

/-- Promise one-one `Sigma^1_1`-hardness of both `EffectiveCantorIso` and
`EffectiveCantorFlipIso` via uniformly `16`-Lipschitz, asymptotically fixed, zero-entropy
computable Cantor homeomorphisms. -/
theorem effectiveCantorIso_sigma11_oneOne_hard {Q : ℕ → Prop} (hQ : IsSigma11 Q) :
    ∃ g : ℕ → ℕ, Primrec g ∧ Function.Injective g ∧
      (∀ n : ℕ, ∃ S₁ S₂ : List ℕ → Bool,
        IsEvenChildTree S₁ ∧ IsEvenChildTree S₂ ∧
        DefinesCantorHomeo (decodeOracle (g n).unpair.1) (treeHomeo S₁) ∧
        DefinesCantorHomeo (decodeOracle (g n).unpair.2) (treeHomeo S₂)) ∧
      (∀ n : ℕ, Q n ↔ EffectiveCantorIso (g n)) ∧
      (∀ n : ℕ, Q n ↔ EffectiveCantorFlipIso (g n)) := by
 rcases hQ with ⟨R, hR, hRQ⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 let treeF : ℕ × List ℕ → Bool := fun p =>
  match p.2 with
  | [] => true
  | _ :: _ => (List.range (p.2.length + 1)).all fun m => b (p.1, p.2.take m)
 have htreeC : Computable treeF :=
  (coLCO (Computable.snd (α := ℕ) (β := List ℕ)) (Computable.const true) (coLA
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
     (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))))
    (hb.comp (Computable.pair ((Computable.fst.comp Computable.fst).comp Computable.fst)
     (Primrec.list_take.to_comp.comp Computable.snd
      ((Computable.snd.comp Computable.fst).comp Computable.fst)))).to₂).to₂).of_eq fun ⟨_,
        l⟩ => by cases l <;> rfl
 have htreeRoot : ∀ n, IsRootedTree (fun u => treeF (n, u)) := fun n =>
  ⟨rfl, fun u a h => by
   cases u with
   | nil => rfl
   | cons c cs =>
    simp only [treeF, List.all_eq_true, List.mem_range] at h ⊢; intro m hm
    have hle : m ≤ (c :: cs).length := by omega
    simp only [List.cons_append, List.all_eq_true, List.mem_range, List.length_cons,
     List.length_append, List.length_nil] at h
    have h1 := h m (by simp only [List.length_cons] at hm; omega)
    have htk : (c :: (cs ++ [a])).take m = (c :: cs).take m :=
     List.take_append_of_le_length (l₁ := c :: cs) hle
    rwa [htk] at h1⟩
 have htreeBranch : ∀ n, HasInfiniteBranch (fun u => treeF (n, u)) ↔ Q n := fun n => by
  rw [hRQ n]
  refine ⟨fun ⟨g, hg⟩ => ⟨g, fun m => (hbiff _).mpr ?_⟩, fun ⟨g, hg⟩ => ⟨g, fun m => ?_⟩⟩
  · have h1 := hg (m + 1)
    have hne : ∃ c cs, seqPrefix g (m + 1) = c :: cs := by
     cases h : seqPrefix g (m + 1) with
     | nil => have := congrArg List.length h; simp [sePL] at this
     | cons c cs => exact ⟨c, cs, rfl⟩
    rcases hne with ⟨c, cs, heq⟩
    have hall : ∀ j < (seqPrefix g (m + 1)).length + 1,
     b (n, (seqPrefix g (m + 1)).take j) = true := by
     simpa [treeF, heq] using h1
    have := hall m (by rw [sePL]; omega)
    rwa [sePT g (Nat.le_succ m)] at this
  · cases m with
    | zero => rfl
    | succ m =>
     cases h : seqPrefix g (m + 1) with
     | nil => rfl
     | cons c cs =>
      simp only [treeF, List.all_eq_true, List.mem_range]; intro j hj; rw [← h, sePL] at hj
      rw [← h, sePT g (by omega)]
      exact (hbiff _).mp (hg j)
 rcases uniform_oracleCode_for_treeHomeo (coKU treeF htreeC (some [])) with
  ⟨idx₁, hidx₁P, hidx₁Inj, hidx₁S⟩
 rcases uniform_oracleCode_for_treeHomeo (coKU treeF htreeC none) with
  ⟨idx₂, hidx₂P, _, hidx₂S⟩
 let g : ℕ → ℕ := fun n => Nat.pair (idx₁ n) (idx₂ n)
 have hgP : Primrec g := Primrec₂.natPair.comp hidx₁P hidx₂P
 have hgInj : Function.Injective g := fun n₁ n₂ h =>
  hidx₁Inj (by simpa [g] using congrArg (fun z => z.unpair.1) h)
 have hdef_unique : ∀ {c : OracleCode} {f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool)},
  DefinesCantorHomeo c f₁ → DefinesCantorHomeo c f₂ → f₁ = f₂ := fun h₁ h₂ =>
  Homeomorph.ext fun x => congrFun (deCMU h₁ h₂) x
 refine ⟨g, hgP, hgInj, fun n => ?_, fun n => ?_, fun n => ?_⟩
 · refine ⟨kbLeftTree (fun u => treeF (n, u)), kbRightTree (fun u => treeF (n, u)),
    kbUFE _ _, kbUFE _ _, ?_, ?_⟩
   · simp only [g, Nat.unpair_pair]; exact hidx₁S n
   · simp only [g, Nat.unpair_pair]; exact hidx₂S n
 · set S₁ := kbLeftTree (fun u => treeF (n, u))
   set S₂ := kbRightTree (fun u => treeF (n, u))
   have hd₁ : DefinesCantorHomeo (decodeOracle (g n).unpair.1) (treeHomeo S₁) := by
    simp only [g, Nat.unpair_pair]; exact hidx₁S n
   have hd₂ : DefinesCantorHomeo (decodeOracle (g n).unpair.2) (treeHomeo S₂) := by
    simp only [g, Nat.unpair_pair]; exact hidx₂S n
   rw [← htreeBranch n, ← kbUnfold_iso_iff_hasInfiniteBranch (htreeRoot n),
    ← treeHomeo_conjugate_iff_rootedTreesIso (S₁ := kbLeftTree _) (S₂ := kbRightTree _) (kbUFE _ _)
     (kbUFE _ _)]
   exact ⟨fun hc => ⟨treeHomeo S₁, treeHomeo S₂, hd₁, hd₂, hc⟩,
    fun ⟨f₁, f₂, hf₁, hf₂, hc⟩ => by rw [hdef_unique hd₁ hf₁, hdef_unique hd₂ hf₂]; exact hc⟩
 · set S₁ := kbLeftTree (fun u => treeF (n, u))
   set S₂ := kbRightTree (fun u => treeF (n, u))
   have hd₁ : DefinesCantorHomeo (decodeOracle (g n).unpair.1) (treeHomeo S₁) := by
    simp only [g, Nat.unpair_pair]; exact hidx₁S n
   have hd₂ : DefinesCantorHomeo (decodeOracle (g n).unpair.2) (treeHomeo S₂) := by
    simp only [g, Nat.unpair_pair]; exact hidx₂S n
   let a₀ := 2 * Nat.pair (Encodable.encode (none : Option (List ℕ))) 0
   let a₁ := 2 * Nat.pair (Encodable.encode (none : Option (List ℕ))) 1
   have hne : a₀ ≠ a₁ := fun h => by
    have hp : Nat.pair (Encodable.encode (none : Option (List ℕ))) 0 =
     Nat.pair (Encodable.encode (none : Option (List ℕ))) 1 := by omega
    have := congrArg (fun z => z.unpair.2) hp; simp at this
   have ha₀ : S₂ [a₀] = true := by
    simp only [S₂, kbRightTree, kbUnfoldFrom, show a₀ % 2 = 0 by simp [a₀], Nat.beq_refl,
     show a₀ / 2 = Nat.pair (Encodable.encode (none : Option (List ℕ))) 0 by simp [a₀],
     Nat.unpair_pair, Encodable.encodek, kbGraphEdge, Bool.true_and]
   have ha₁ : S₂ [a₁] = true := by
    simp only [S₂, kbRightTree, kbUnfoldFrom, show a₁ % 2 = 0 by simp [a₁], Nat.beq_refl,
     show a₁ / 2 = Nat.pair (Encodable.encode (none : Option (List ℕ))) 1 by simp [a₁],
     Nat.unpair_pair, Encodable.encodek, kbGraphEdge, Bool.true_and]
   have hnosym := treeHomeo_not_conjugate_symm S₁ S₂ hne ha₀ ha₁
   rw [← htreeBranch n, ← kbUnfold_iso_iff_hasInfiniteBranch (htreeRoot n),
    ← treeHomeo_conjugate_iff_rootedTreesIso (S₁ := kbLeftTree _) (S₂ := kbRightTree _) (kbUFE _ _)
     (kbUFE _ _)]
   refine ⟨fun hc => ⟨treeHomeo S₁, treeHomeo S₂, hd₁, hd₂, Or.inl hc⟩,
    fun ⟨f₁, f₂, hf₁, hf₂, hc⟩ => ?_⟩
   rw [← hdef_unique hd₁ hf₁, ← hdef_unique hd₂ hf₂] at hc; exact hc.resolve_right hnosym

/-- Main theorem (resolving Ville Salo's MathOverflow question 371102): the index set
`EffectiveCantorIso` of Godel-coded pairs of oracle Turing machines defining topologically
conjugate homeomorphisms of `X = {0, 1}^Nat` is `Sigma^1_1`-complete. -/
theorem effectiveCantorIso_sigma11_complete : IsSigma11Complete EffectiveCantorIso :=
  ⟨isSigma11_effectiveCantorIso_and_flip.1, fun _ hQ => by
    rcases effectiveCantorIso_sigma11_oneOne_hard hQ with ⟨g, hgP, _, _, hiff, _⟩
    exact ⟨g, hgP.to_comp, hiff⟩⟩

/-- Flip-conjugacy strengthening: the index set `EffectiveCantorFlipIso` of Godel-coded pairs of
oracle machines defining flip-conjugate homeomorphisms of `X = {0, 1}^Nat` is also
`Sigma^1_1`-complete. -/
theorem effectiveCantorFlipIso_sigma11_complete : IsSigma11Complete EffectiveCantorFlipIso :=
  ⟨isSigma11_effectiveCantorIso_and_flip.2, fun _ hQ => by
    rcases effectiveCantorIso_sigma11_oneOne_hard hQ with ⟨g, hgP, _, _, _, hiff⟩
    exact ⟨g, hgP.to_comp, hiff⟩⟩

/-- Analytical and arithmetical non-membership: `EffectiveCantorIso` is neither `Pi^1_1`, nor
hyperarithmetical (`Delta^1_1`), nor in any finite level of the arithmetical hierarchy. -/
theorem effectiveCantorIso_not_pi11_delta11_arithmetical :
    ¬IsPi11 EffectiveCantorIso ∧
      ¬IsDelta11 EffectiveCantorIso ∧
      ¬IsArithmetical EffectiveCantorIso :=
  hierarchy_separation_of_isSigma11Complete effectiveCantorIso_sigma11_complete

private def raIB (f : ℕ → Bool) (pol : Bool) (a : ℕ) : ℕ :=
  ((List.range a).filter fun i => f i == pol).length
private lemma coRIB {f : ℕ → Bool} (hf : Computable f) :
 Computable (fun a : ℕ => raIB f (f a) a) := by
 have hbeq : Primrec₂ (fun x y : Bool => x == y) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.not.comp Primrec.snd)).to₂.of_eq
   fun x y => by cases x <;> cases y <;> rfl
 exact (Primrec.list_length.to_comp.comp
  (coLF1 (Primrec.list_range.to_comp.comp (Computable.id (α := ℕ)))
   ((hbeq.to_comp.comp (hf.comp Computable.snd)
    (hf.comp Computable.fst)).of_eq fun _ => rfl).to₂)).of_eq fun _ => rfl
private lemma coNOB {f : ℕ → Bool} (hf : Computable f)
 (htot : ∀ (pol : Bool) (r : ℕ), ∃! a : ℕ, f a = pol ∧ raIB f pol a = r) :
 ∃ fn : Bool → ℕ → ℕ, Computable₂ fn ∧
  ∀ (pol : Bool) (r : ℕ), f (fn pol r) = pol ∧ raIB f pol (fn pol r) = r := by
 have hbeq : Primrec₂ (fun x y : Bool => x == y) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.not.comp Primrec.snd)).to₂.of_eq
   fun x y => by cases x <;> cases y <;> rfl
 have hrk : Computable (fun q : (Bool × ℕ) × ℕ => raIB f q.1.1 q.2) :=
  (Primrec.list_length.to_comp.comp (coLF1 (Primrec.list_range.to_comp.comp Computable.snd)
    ((hbeq.to_comp.comp (hf.comp Computable.snd)
     ((Computable.fst.comp Computable.fst).comp Computable.fst)).of_eq
     fun _ => rfl).to₂)).of_eq fun _ => rfl
 have htest : Computable₂ (fun (br : Bool × ℕ) (m : ℕ) =>
  (f m == br.1) && Nat.beq (raIB f br.1 m) br.2) :=
  (Primrec.and.to_comp.comp
   (hbeq.to_comp.comp (hf.comp Computable.snd) (Computable.fst.comp Computable.fst))
   (prNB.to_comp.comp hrk (Computable.snd.comp Computable.fst))).to₂
 have hpart : Partrec (fun br : Bool × ℕ =>
  Nat.rfind fun m => Part.some ((f m == br.1) && Nat.beq (raIB f br.1 m) br.2)) :=
  Partrec.rfind htest.partrec
 choose fn hfn using fun pol r => (htot pol r).exists
 have hmem : ∀ br : Bool × ℕ, fn br.1 br.2 ∈
  Nat.rfind (fun m => Part.some ((f m == br.1) && Nat.beq (raIB f br.1 m) br.2)) :=
  fun ⟨pol, r⟩ => by
   refine Nat.mem_rfind.mpr ⟨by simp [(hfn pol r).1, (hfn pol r).2], fun {j} hj => ?_⟩
   rw [Part.mem_some_iff, eq_comm, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
   by_cases hfj : f j = pol
   · right; cases hc : Nat.beq (raIB f pol j) r; · rfl
     have heq := (htot pol r).unique ⟨hfj, (naBET _ _).mp hc⟩ (hfn pol r)
     exact absurd hj (by dsimp only; omega)
   · exact Or.inl hfj
 exact ⟨fn, (Partrec.of_eq_tot hpart hmem).to₂, hfn⟩
private lemma coOE {p q : ℕ → Bool} (hp : Computable p) (hq : Computable q)
 (hpI : {a | p a = true}.Infinite) (hqI : {b | q b = true}.Infinite)
 (hpC : {a | p a = false}.Infinite) (hqC : {b | q b = false}.Infinite) :
 ∃ e : ℕ ≃ ℕ, (∀ a, p a = q (e a)) ∧ Computable (fun a => (e a, e.symm a)) := by
 let nthOf : (ℕ → Bool) → Bool → ℕ →. ℕ := fun f pol r =>
  Nat.rfind fun m => Part.some ((f m == pol) && Nat.beq (raIB f pol m) r)
 have hnth_tot : ∀ (f : ℕ → Bool) (pol : Bool), {a | f a = pol}.Infinite →
  ∀ r : ℕ, ∃! m : ℕ, f m = pol ∧ raIB f pol m = r := fun f pol hinf r => by
  induction r with
  | zero =>
   let m := Nat.find hinf.nonempty
   have hm : f m = pol := Nat.find_spec hinf.nonempty
   have hr0 : raIB f pol m = 0 := by
    simp only [raIB, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range]
    intro i hi hfi; exact Nat.find_min hinf.nonempty hi (beq_iff_eq.mp hfi)
   refine ⟨m, ⟨hm, hr0⟩, fun m' ⟨hm', hr'⟩ => ?_⟩
   rcases lt_trichotomy m' m with hlt | heq | hgt
   · exact absurd hm' (Nat.find_min hinf.nonempty hlt)
   · exact heq
   · simp only [raIB, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range] at hr'
     exact absurd (beq_iff_eq.mpr hm) (hr' m hgt)
  | succ r ih =>
   rcases ih with ⟨m₀, ⟨hm₀, hrm₀⟩, _⟩
   have hex := hinf.exists_gt m₀
   let m := Nat.find hex
   have hm : f m = pol ∧ m₀ < m := Nat.find_spec hex
   have hsplit : ∀ {u v : ℕ}, u < v → f u = pol → (∀ s, u < s → s < v → f s ≠ pol) →
    raIB f pol v = raIB f pol u + 1 := fun {u v} huv hfu hgap => by
    have hsp : List.range v =
     List.range u ++ (u :: (List.range (v - u - 1)).map (· + (u + 1))) := by
     refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
     simp only [List.getElem_range]
     by_cases hiu : i < u
     · rw [List.getElem_append_left (by simp [hiu]), List.getElem_range]
     · rw [List.getElem_append_right (by simp; omega)]
       by_cases heq : i = u
       · subst heq; simp
       · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - u ≠ 0 by omega)
         simp only [List.length_range, hj, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]; omega
    have htl : List.filter (fun i => f i == pol)
     (List.map (· + (u + 1)) (List.range (v - u - 1))) = [] := by
     rw [List.filter_eq_nil_iff]; intro s hs; simp only [List.mem_map, List.mem_range] at hs
     rcases hs with ⟨j, hj, rfl⟩
     have hlt : j + (u + 1) < v := by omega
     simp [beq_eq_false_iff_ne.mpr (hgap (j + (u + 1)) (by omega) hlt)]
    simp [raIB, hsp, hfu, htl]
   have hrm : raIB f pol m = r + 1 :=
    hrm₀ ▸ hsplit hm.2 hm₀ fun s h1 h2 hfs => Nat.find_min hex h2 ⟨hfs, h1⟩
   refine ⟨m, ⟨hm.1, hrm⟩, fun m' ⟨hm', hr'⟩ => ?_⟩
   have hmono : ∀ {x y : ℕ}, x < y → f x = pol → raIB f pol x < raIB f pol y :=
    fun {x y} hxy hfx => by
     have hsub : List.range (x + 1) <+: List.range y :=
      ⟨(List.range (y - (x + 1))).map (· + (x + 1)),
       List.ext_getElem (by simp; omega) fun i h1 h2 => by
        simp only [List.getElem_range]
        by_cases hi : i < x + 1
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega⟩
     rcases hsub with ⟨tl, htl⟩
     simp only [raIB, ← htl, List.filter_append, List.length_append, List.range_succ,
      List.filter_cons, hfx, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      List.length_cons, List.length_nil]
     omega
   rcases lt_trichotomy m' m with hlt | heq | hgt
   · have := hmono hlt hm'; omega
   · exact heq
   · have := hmono hgt hm.1; omega
 rcases coNOB hp (fun pol => hnth_tot p pol (Bool.casesOn pol hpC hpI)) with
  ⟨nthP, hnthPC, hnthP⟩
 rcases coNOB hq (fun pol => hnth_tot q pol (Bool.casesOn pol hqC hqI)) with
  ⟨nthQ, hnthQC, hnthQ⟩
 let fwd : ℕ → ℕ := fun a => nthQ (p a) (raIB p (p a) a)
 let bwd : ℕ → ℕ := fun b => nthP (q b) (raIB q (q b) b)
 have hlinv : Function.LeftInverse bwd fwd := fun a => by
  dsimp only [fwd, bwd]
  rcases hnthQ (p a) (raIB p (p a) a) with ⟨h1, h2⟩
  rw [h1, h2]
  have hpInf : {k | p k = p a}.Infinite := Bool.casesOn (p a) hpC hpI
  exact (hnth_tot p (p a) hpInf (raIB p (p a) a)).unique (hnthP (p a) _) ⟨rfl, rfl⟩
 have hrinv : Function.RightInverse bwd fwd := fun b => by
  dsimp only [fwd, bwd]
  rcases hnthP (q b) (raIB q (q b) b) with ⟨h1, h2⟩
  rw [h1, h2]
  exact (hnth_tot q (q b) (Bool.casesOn (q b) hqC hqI)
   (raIB q (q b) b)).unique (hnthQ (q b) _) ⟨rfl, rfl⟩
 have hfwdC : Computable fwd := hnthQC.comp hp (coRIB hp)
 have hbwdC : Computable bwd := hnthPC.comp hq (coRIB hq)
 exact ⟨⟨fwd, bwd, hlinv, hrinv⟩, fun a => (hnthQ (p a) _).1.symm, Computable.pair hfwdC hbwdC⟩
private def si0GO (b : (ℕ × ℕ) × (ℕ × ℕ) → Bool) (n k m : ℕ) : Bool :=
 let cnt := (List.range m).foldl
  (fun r s =>
   if (List.range (r + 1)).all (fun a => (List.range (s + 1)).any fun w => b ((n, k), (a, w)))
   then r + 1 else r) 0
 (List.range (cnt + 1)).all fun a => (List.range (m + 1)).any fun w => b ((n, k), (a, w))
private lemma coS0G {b : (ℕ × ℕ) × (ℕ × ℕ) → Bool} (hb : Computable b) :
 Computable (fun q : (ℕ × ℕ) × ℕ => si0GO b q.1.1 q.1.2 q.2) := by
 have hanyBase : Computable (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
  (List.range (u.1.2 + 1)).any fun w => b (u.1.1, (u.2, w))) := by
  have hnotB : Computable₂ (fun (u : ((ℕ × ℕ) × ℕ) × ℕ) (w : ℕ) => !b (u.1.1, (u.2, w))) :=
   (Primrec.not.to_comp.comp (hb.comp (Computable.pair
    ((Computable.fst.comp Computable.fst).comp Computable.fst)
    (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))).to₂
  have hallB := coLA (Primrec.list_range.to_comp.comp
   (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))) hnotB
  refine (Primrec.not.to_comp.comp hallB).of_eq fun u => ?_
  induction List.range (u.1.2 + 1) with
  | nil => rfl
  | cons _ _ ih => simp [List.all_cons, List.any_cons, ← ih]
 have hchkBase : Computable (fun v : ((ℕ × ℕ) × ℕ) × ℕ =>
  (List.range (v.2 + 1)).all fun a =>
   (List.range (v.1.2 + 1)).any fun w => b (v.1.1, (a, w))) :=
  coLA (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
   (hanyBase.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
 have hchkStep : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
  (List.range (z.2.1 + 1)).all fun a =>
   (List.range (z.2.2 + 1)).any fun w => b (z.1.1, (a, w))) :=
  (hchkBase.comp (Computable.pair
   (Computable.pair (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))
   (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
 have hcnt : Computable (fun q : (ℕ × ℕ) × ℕ => (List.range q.2).foldl
  (fun r s => if ((List.range (r + 1)).all fun a =>
   (List.range (s + 1)).any fun w => b (q.1, (a, w))) = true then r + 1 else r) 0) :=
  coLF (Primrec.list_range.to_comp.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)))
   (Computable.const 0)
   (comp_if hchkStep (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
    (Computable.fst.comp Computable.snd)).to₂
 exact (hchkBase.comp (Computable.pair Computable.id hcnt)).of_eq fun _ => rfl

/-- Exact `Sigma^0_3`-completeness of the effective (computable) conjugacy problem
`EffectiveCantorComputableIso`: restricting the intertwining homeomorphism `phi` to be computable
collapses the complexity from `Sigma^1_1`-complete to the third level `Sigma^0_3` of the
arithmetical hierarchy. -/
theorem effectiveCantorComputableIso_sigma03_complete :
    IsSigma03Complete EffectiveCantorComputableIso := by
 refine ⟨isS0E, fun Q hQ => ?_⟩
 rcases hQ with ⟨R, hR, hRQ⟩
 rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
 let grandOk : ℕ → ℕ → ℕ → Bool := si0GO b
 have hgrandC : Computable (fun q : (ℕ × ℕ) × ℕ => grandOk q.1.1 q.1.2 q.2) := coS0G hb
 have hgrand_iff : ∀ n k, {m | grandOk n k m = true}.Infinite ↔
  ∀ a, ∃ w, b ((n, k), (a, w)) = true := by
  intro n k
  let cntAt : ℕ → ℕ := fun m => (List.range m).foldl
   (fun r s =>
    if (List.range (r + 1)).all (fun a => (List.range (s + 1)).any fun w => b ((n, k), (a, w)))
    then r + 1 else r) 0
  have hcnt_step : ∀ m, cntAt (m + 1) = if grandOk n k m then cntAt m + 1 else cntAt m :=
   fun m => by simp [cntAt, grandOk, si0GO, List.range_succ]
  have hcnt_mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → cntAt m₁ ≤ cntAt m₂ := fun {m₁ m₂} h => by
   induction h with
   | refl => exact le_rfl
   | @step m _ ih => rw [hcnt_step]; split_ifs <;> omega
  have hcnt_len : ∀ m, cntAt m = ((List.range m).filter (grandOk n k)).length := fun m => by
   induction m with
   | zero => rfl
   | succ m ih =>
    rw [hcnt_step, List.range_succ, List.filter_append, List.length_append, ← ih]
    cases hgm : grandOk n k m <;> simp [hgm]
  constructor
  · intro hinf a
    have hunb : ∀ r, ∃ m, r ≤ cntAt m := fun r => by
     induction r with
     | zero => exact ⟨0, Nat.zero_le _⟩
     | succ r ih =>
      rcases ih with ⟨m₀, hm₀⟩
      rcases hinf.exists_gt m₀ with ⟨m₁, hm₁, hgt⟩
      refine ⟨m₁ + 1, ?_⟩
      have := hcnt_mono (le_of_lt hgt)
      have hgm : grandOk n k m₁ = true := hm₁
      rw [hcnt_step, if_pos hgm]; omega
    rcases hunb a with ⟨m₀, hm₀⟩
    rcases hinf.exists_gt m₀ with ⟨m₁, hm₁, hgt⟩
    have ham : a < cntAt m₁ + 1 := by have := hcnt_mono (le_of_lt hgt); omega
    have hall := List.all_eq_true.mp hm₁ a (List.mem_range.mpr ham)
    rcases List.any_eq_true.mp hall with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · intro hall
    choose w hw using hall
    refine Set.infinite_iff_exists_gt.mpr fun m₀ => ?_
    let r := cntAt (m₀ + 1)
    let W := ((List.range (r + 1)).map w).foldl max (m₀ + 1)
    have hW_ge : ∀ x ∈ (m₀ + 1) :: (List.range (r + 1)).map w, x ≤ W := by
     have hfl : ∀ (l : List ℕ) (init y : ℕ), y = init ∨ y ∈ l → y ≤ l.foldl max init := by
      intro l; induction l with
      | nil => intro init y hy; cases hy with | inl h => exact h ▸ le_rfl | inr h => cases h
      | cons c cs ih =>
       intro init y hy
       cases hy with
       | inl h0 =>
        rw [h0]; exact le_trans (le_max_left init c) (ih (max init c) (max init c) (Or.inl rfl))
       | inr h1 =>
        cases List.mem_cons.mp h1 with
        | inl h2 =>
         rw [h2]; exact le_trans (le_max_right init c) (ih (max init c) (max init c) (Or.inl rfl))
        | inr hm => exact ih (max init c) y (Or.inr hm)
     intro x hx; cases List.mem_cons.mp hx with
     | inl h0 => exact hfl _ (m₀ + 1) x (Or.inl h0)
     | inr hm => exact hfl _ (m₀ + 1) x (Or.inr hm)
    have hm1W : m₀ + 1 ≤ W := hW_ge (m₀ + 1) (List.Mem.head _)
    by_cases hex : ∃ s, m₀ + 1 ≤ s ∧ s < W ∧ grandOk n k s = true
    · rcases hex with ⟨s, hs, _, hok⟩; exact ⟨s, hok, by omega⟩
    · push Not at hex
      have hconst : cntAt W = r := by
       suffices hc : ∀ M ≥ m₀ + 1, (∀ s, m₀ + 1 ≤ s → s < M → grandOk n k s ≠ true) →
        cntAt M = r from hc W hm1W fun s h1 h2 => hex s h1 h2
       intro M hM; induction M, hM using Nat.le_induction with
       | base => intro _; rfl
       | succ s hs ih =>
        intro hno; rw [hcnt_step]
        have hf : grandOk n k s = false := Bool.eq_false_iff.mpr (hno s hs (Nat.lt_succ_self s))
        rw [hf, if_neg Bool.false_ne_true, ih fun t h1 h2 => hno t h1 (Nat.lt_succ_of_lt h2)]
      refine ⟨W, ?_, by omega⟩
      change ((List.range (cntAt W + 1)).all _) = true; rw [hconst]
      refine List.all_eq_true.mpr fun a ha => List.any_eq_true.mpr ⟨w a,
       List.mem_range.mpr ?_, hw a⟩
      have := hW_ge (w a) (List.Mem.tail _ (List.mem_map.mpr ⟨a, ha, rfl⟩)); omega
 let treeL : ℕ × List ℕ → Bool := fun p =>
  match p.2 with
  | [] => true
  | [c] => Nat.beq (c % 2) 0
  | [c, d] => Nat.beq (c % 2) 0 && Nat.beq (d % 2) 0 && grandOk p.1 (c / 2).unpair.1 (d / 2)
  | _ :: _ :: _ :: _ => false
 let treeR : ℕ × List ℕ → Bool := fun p =>
  match p.2 with
  | [] => true
  | [c] => Nat.beq (c % 2) 0
  | [c, d] =>
   Nat.beq (c % 2) 0 && Nat.beq (d % 2) 0 &&
    match c / 2 with
    | 0 => true
    | s + 1 => grandOk p.1 s.unpair.1 (d / 2)
  | _ :: _ :: _ :: _ => false
 have htreeLC : Computable treeL := by
  have h2 : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
   match q.2.2 with
   | [] => Nat.beq (q.1.2.1 % 2) 0 && Nat.beq (q.2.1 % 2) 0 &&
    grandOk q.1.1.1 (q.1.2.1 / 2).unpair.1 (q.2.1 / 2)
   | _ :: _ => false) := by
   have hc : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) => q.1.2.1) :=
    (Computable.fst.comp Computable.snd).comp Computable.fst
   have hc0 := prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hc (Computable.const 2)) (Computable.const 0)
   have hd : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) => q.2.1) :=
    Computable.fst.comp Computable.snd
   have hd0 := prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hd (Computable.const 2)) (Computable.const 0)
   have hgk := (hgrandC.comp (Computable.pair
    (Computable.pair ((Computable.fst.comp Computable.fst).comp Computable.fst)
     ((Primrec.fst.comp Primrec.unpair).to_comp.comp (Primrec.nat_div.to_comp.comp
       ((Computable.fst.comp Computable.snd).comp Computable.fst) (Computable.const 2))))
    (Primrec.nat_div.to_comp.comp hd
     (Computable.const 2)))).of_eq fun _ => rfl
   exact (coLCO (Computable.snd.comp Computable.snd)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc0 hd0) hgk)
    (Computable.const false).to₂).of_eq fun ⟨_, _, l⟩ => by cases l <;> rfl
  have h1 : Computable (fun q : (ℕ × List ℕ) × (ℕ × List ℕ) =>
   match q.2.2 with
   | [] => Nat.beq (q.2.1 % 2) 0
   | d :: ds => match ds with
    | [] => Nat.beq (q.2.1 % 2) 0 && Nat.beq (d % 2) 0 &&
     grandOk q.1.1 (q.2.1 / 2).unpair.1 (d / 2)
    | _ :: _ => false) :=
   (coLCO (Computable.snd.comp Computable.snd) (prNB.to_comp.comp (Primrec.nat_mod.to_comp.comp
     (Computable.fst.comp Computable.snd) (Computable.const 2)) (Computable.const 0))
    h2.to₂).of_eq fun ⟨_, _, l⟩ => by cases l <;> rfl
  exact (coLCO Computable.snd (Computable.const true) h1.to₂).of_eq fun ⟨_, l⟩ => by
   match l with | [] => rfl | [_] => rfl | [_, _] => rfl | _ :: _ :: _ :: _ => rfl
 have htreeRC : Computable treeR := by
  have h2 : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
   match q.2.2 with
   | [] => Nat.beq (q.1.2.1 % 2) 0 && Nat.beq (q.2.1 % 2) 0 &&
    match q.1.2.1 / 2 with | 0 => true | s + 1 => grandOk q.1.1.1 s.unpair.1 (q.2.1 / 2)
   | _ :: _ => false) := by
   have hc : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) => q.1.2.1) :=
    (Computable.fst.comp Computable.snd).comp Computable.fst
   have hc0 := prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hc (Computable.const 2)) (Computable.const 0)
   have hd : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) => q.2.1) :=
    Computable.fst.comp Computable.snd
   have hd0 := prNB.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hd (Computable.const 2)) (Computable.const 0)
   have hbr := (hgrandC.comp (Computable.pair
    (Computable.pair (((Computable.fst.comp Computable.fst).comp Computable.fst).comp
     Computable.fst)
     ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd))
    (Primrec.nat_div.to_comp.comp (hd.comp Computable.fst) (Computable.const 2)))).of_eq
    fun _ => rfl
   have hch : Computable (fun q : ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
    match q.1.2.1 / 2 with
    | 0 => true | s + 1 => grandOk q.1.1.1 s.unpair.1 (q.2.1 / 2)) :=
    (Computable.nat_casesOn (Primrec.nat_div.to_comp.comp hc (Computable.const 2))
     (Computable.const true) hbr.to₂).of_eq fun q => by cases q.1.2.1 / 2 <;> rfl
   exact (coLCO (Computable.snd.comp Computable.snd)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc0 hd0) hch)
    (Computable.const false).to₂).of_eq fun ⟨_, _, l⟩ => by cases l <;> rfl
  have h1 : Computable (fun q : (ℕ × List ℕ) × (ℕ × List ℕ) =>
   match q.2.2 with
   | [] => Nat.beq (q.2.1 % 2) 0
   | d :: ds => match ds with
    | [] => Nat.beq (q.2.1 % 2) 0 && Nat.beq (d % 2) 0 &&
     match q.2.1 / 2 with | 0 => true | s + 1 => grandOk q.1.1 s.unpair.1 (d / 2)
    | _ :: _ => false) :=
   (coLCO (Computable.snd.comp Computable.snd) (prNB.to_comp.comp (Primrec.nat_mod.to_comp.comp
     (Computable.fst.comp Computable.snd) (Computable.const 2)) (Computable.const 0))
    h2.to₂).of_eq fun ⟨_, _, l⟩ => by cases l <;> rfl
  exact (coLCO Computable.snd (Computable.const true) h1.to₂).of_eq fun ⟨_, l⟩ => by
   match l with | [] => rfl | [_] => rfl | [_, _] => rfl | _ :: _ :: _ :: _ => rfl
 rcases uniform_oracleCode_for_treeHomeo htreeLC with ⟨idxL, hidxLP, _, hidxLS⟩
 rcases uniform_oracleCode_for_treeHomeo htreeRC with ⟨idxR, hidxRP, _, hidxRS⟩
 have hdef_unique : ∀ {c : OracleCode} {f₁ f₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool)},
  DefinesCantorHomeo c f₁ → DefinesCantorHomeo c f₂ → f₁ = f₂ := fun h₁ h₂ =>
  Homeomorph.ext fun x => congrFun (deCMU h₁ h₂) x
 refine ⟨fun n => Nat.pair (idxL n) (idxR n),
  (Primrec₂.natPair.comp hidxLP hidxRP).to_comp, fun n => ?_⟩
 rw [hRQ n]
 set SL : List ℕ → Bool := fun u => treeL (n, u)
 set SR : List ℕ → Bool := fun u => treeR (n, u)
 have hSL : IsRootedTree SL := ⟨rfl, fun u a h => by
  cases u with
  | nil => rfl
  | cons c cs => cases cs with
   | nil =>
    change (Nat.beq (c % 2) 0 && Nat.beq (a % 2) 0 && _) = true at h
    simp only [Bool.and_eq_true] at h; exact h.1.1
   | cons d ds => cases ds <;> cases h⟩
 have hSR : IsRootedTree SR := ⟨rfl, fun u a h => by
  cases u with
  | nil => rfl
  | cons c cs => cases cs with
   | nil =>
    change (Nat.beq (c % 2) 0 && Nat.beq (a % 2) 0 && _) = true at h
    simp only [Bool.and_eq_true] at h; exact h.1.1
   | cons d ds => cases ds <;> cases h⟩
 constructor
 · rintro ⟨k₀, hk₀⟩
   have hinfK : {m | grandOk n k₀ m = true}.Infinite :=
    (hgrand_iff n k₀).mpr fun a => by rcases hk₀ a with ⟨w, hw⟩; exact ⟨w, (hbiff _).mp hw⟩
   let pG : ℕ → Bool := fun d => Nat.beq (d % 2) 0 && grandOk n k₀ (d / 2)
   let qG : ℕ → Bool := fun d => Nat.beq (d % 2) 0
   have hgk0C : Computable (fun d : ℕ => grandOk n k₀ (d / 2)) :=
    (hgrandC.comp (Computable.pair (Computable.const (n, k₀))
     (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)))).of_eq fun _ => rfl
   have hpGC : Computable pG := (Primrec.and.to_comp.comp
    (prNB.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id
     (Computable.const 2)) (Computable.const 0)) hgk0C).of_eq fun _ => rfl
   have hqGC : Computable qG := prNB.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.id
     (Computable.const 2)) (Computable.const 0)
   have hpGI : {d | pG d = true}.Infinite := by
    have : (fun m => 2 * m) '' {m | grandOk n k₀ m = true} ⊆ {d | pG d = true} := by
     rintro _ ⟨m, hm, rfl⟩; change (Nat.beq ((2 * m) % 2) 0 && grandOk n k₀ (2 * m / 2)) = true
     have h1 : (2 * m) % 2 = 0 := by omega
     have h2 : 2 * m / 2 = m := by omega
     rw [h1, h2]; exact hm
    exact (hinfK.image fun _ _ _ _ h => by omega).mono this
   have hqGI : {d | qG d = true}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun m => 2 * m)
      (fun m₁ m₂ (h : 2 * m₁ = 2 * m₂) => by omega)
     fun m => by change Nat.beq ((2 * m) % 2) 0 = true; simp
   have hpGC' : {d | pG d = false}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun m => 2 * m + 1)
      (fun m₁ m₂ (h : 2 * m₁ + 1 = 2 * m₂ + 1) => by omega)
     fun m => by
      change (Nat.beq ((2 * m + 1) % 2) 0 && _) = false
      simp [show (2 * m + 1) % 2 = 1 by omega]
   have hqGC' : {d | qG d = false}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun m => 2 * m + 1)
      (fun m₁ m₂ (h : 2 * m₁ + 1 = 2 * m₂ + 1) => by omega)
     fun m => by
      change Nat.beq ((2 * m + 1) % 2) 0 = false; rw [show (2 * m + 1) % 2 = 1 by omega]; rfl
   rcases coOE hpGC hqGC hpGI hqGI hpGC' hqGC' with ⟨eG, heGP, heGC⟩
   let rootF : ℕ → ℕ := fun c =>
    if c % 2 = 1 then c
    else
     let s := c / 2
     if s.unpair.1 = k₀ then
      match s.unpair.2 with
      | 0 => 0
      | j + 1 => 2 * (Nat.pair k₀ j + 1)
     else 2 * (s + 1)
   let rootB : ℕ → ℕ := fun c =>
    if c % 2 = 1 then c
    else
     match c / 2 with
     | 0 => 2 * Nat.pair k₀ 0
     | s + 1 =>
      if s.unpair.1 = k₀ then 2 * Nat.pair k₀ (s.unpair.2 + 1)
      else 2 * s
   have hrootL : Function.LeftInverse rootB rootF := fun c => by
    by_cases ho : c % 2 = 1
    · simp [rootF, rootB, ho]
    · have hc : 2 * (c / 2) = c := by omega
      by_cases hk : (c / 2).unpair.1 = k₀
      · cases hj : (c / 2).unpair.2 with
        | zero =>
         have hrf0 : rootF c = 0 := by simp [rootF, ho, hk, hj]
         rw [hrf0]
         have hrb0 : rootB 0 = 2 * Nat.pair k₀ 0 := rfl
         rw [hrb0, ← hk, ← hj, Nat.pair_unpair, hc]
        | succ j =>
         have hrf1 : rootF c = 2 * (Nat.pair k₀ j + 1) := by simp [rootF, ho, hk, hj]
         rw [hrf1]; dsimp only [rootB]
         rw [if_neg (by omega), show 2 * (Nat.pair k₀ j + 1) / 2 = Nat.pair k₀ j + 1 by omega]
         dsimp only
         rw [if_pos (congrArg Prod.fst (Nat.unpair_pair k₀ j)),
             congrArg Prod.snd (Nat.unpair_pair k₀ j),
          ← hk, ← hj, Nat.pair_unpair, hc]
      · have hm : 2 * (c / 2 + 1) % 2 = 0 := by omega
        have hd : 2 * (c / 2 + 1) / 2 = c / 2 + 1 := by omega
        simp [rootF, rootB, ho, hk, hm, hd, hc]
   have hrootR : Function.RightInverse rootB rootF := fun c => by
    by_cases ho : c % 2 = 1
    · simp [rootF, rootB, ho]
    · have hc : 2 * (c / 2) = c := by omega
      cases hs : c / 2 with
      | zero =>
       have hm : 2 * Nat.pair k₀ 0 % 2 = 0 := by omega
       have hd : 2 * Nat.pair k₀ 0 / 2 = Nat.pair k₀ 0 := by omega
       simp [rootB, rootF, ho, hs, hm, hd]; omega
      | succ s =>
       by_cases hk : s.unpair.1 = k₀
       · have hm : 2 * Nat.pair k₀ (s.unpair.2 + 1) % 2 = 0 := by omega
         have hd : 2 * Nat.pair k₀ (s.unpair.2 + 1) / 2 = Nat.pair k₀ (s.unpair.2 + 1) := by omega
         have hrb1 : rootB c = 2 * Nat.pair k₀ (s.unpair.2 + 1) := by simp [rootB, ho, hs, hk]
         rw [hrb1]; dsimp only [rootF]
         rw [if_neg (by omega), hd, if_pos (congrArg Prod.fst (Nat.unpair_pair _ _)),
           congrArg Prod.snd (Nat.unpair_pair _ _)]
         dsimp only; rw [← hk, Nat.pair_unpair]; omega
       · have hm : 2 * s % 2 = 0 := by omega
         have hd : 2 * s / 2 = s := by omega
         simp [rootB, rootF, ho, hs, hk, hm, hd]; omega
   let eRoot : ℕ ≃ ℕ := ⟨rootF, rootB, hrootL, hrootR⟩
   let c₀ := 2 * Nat.pair k₀ 0
   let α : List ℕ → ℕ ≃ ℕ := fun τ =>
    match τ with
    | [] => eRoot
    | [c] => if Nat.beq c c₀ then eG else Equiv.refl ℕ
    | _ :: _ :: _ => Equiv.refl ℕ
   have hpres : ∀ τ a, SL (τ ++ [a]) = SR (apAS α τ ++ [α τ a]) := fun τ a => by
    match τ with
    | [] =>
     change SL [a] = SR [rootF a]
     by_cases ho : a % 2 = 1
     · change Nat.beq (a % 2) 0 = Nat.beq (rootF a % 2) 0; simp [rootF, ho]
     · have hm : a % 2 = 0 := by omega
       have hrf : rootF a % 2 = 0 := by
        dsimp only [rootF]; rw [if_neg ho]
        split_ifs
        · rcases (a / 2).unpair.2 with _ | _
          · rfl
          · dsimp only; omega
        · omega
       simp [SL, SR, treeL, treeR, hm, hrf]
    | [c] =>
     have hseq1 : apAS α [c] = [rootF c] := rfl
     rw [hseq1]
     by_cases hcc : c = c₀
     · subst hcc
       have hrf0 : rootF c₀ = 0 := by
        have hm : c₀ % 2 = 0 := by simp [c₀]
        have hd : c₀ / 2 = Nat.pair k₀ 0 := by simp [c₀]
        simp [rootF, hm, hd]
       have hαc : α [c₀] a = eG a := by simp [α]
       rw [hrf0, hαc]
       have h1 : SL [c₀, a] = pG a := by
        have hm : c₀ % 2 = 0 := by simp [c₀]
        have hd : c₀ / 2 = Nat.pair k₀ 0 := by simp [c₀]
        simp [SL, treeL, pG, hm, hd]
       have h2 : SR [0, eG a] = qG (eG a) := by simp [SR, treeR, qG]
       change (Nat.beq (c₀ % 2) 0 && Nat.beq (a % 2) 0 && grandOk n (c₀ / 2).unpair.1 (a / 2)) =
        (Nat.beq 0 0 && Nat.beq (eG a % 2) 0 && true)
       have hc0m : Nat.beq (c₀ % 2) 0 = true := by rw [show c₀ % 2 = 0 by omega]; rfl
       have hc0k : (c₀ / 2).unpair.1 = k₀ := by
        rw [show c₀ / 2 = Nat.pair k₀ 0 by omega, Nat.unpair_pair]
       simpa [hc0m, hc0k, pG, qG] using heGP a
     · have hne : Nat.beq c c₀ = false := by
        cases hc : Nat.beq c c₀; · rfl
        exact absurd ((naBET _ _).mp hc) hcc
       have hαc : α [c] a = a := by
        have hnb : Nat.beq c c₀ = false := by
         cases hb0 : Nat.beq c c₀; · rfl
         exact absurd ((naBET _ _).mp hb0) hcc
        dsimp only [α]; rw [if_neg (by rw [hnb]; exact Bool.false_ne_true)]; rfl
       rw [hαc]
       by_cases ho : c % 2 = 1
       · have hnb : Nat.beq (c % 2) 0 = false := by rw [ho]; rfl
         have hrf : rootF c = c := if_pos ho
         change (Nat.beq (c % 2) 0 && _ && _) = (Nat.beq (rootF c % 2) 0 && _ && _)
         rw [hrf, hnb]; rfl
       · have hm : c % 2 = 0 := by omega
         by_cases hk : (c / 2).unpair.1 = k₀
         · cases hj : (c / 2).unpair.2 with
           | zero =>
            exfalso; refine hcc ?_
            have : c / 2 = Nat.pair k₀ 0 := by rw [← hk, ← hj, Nat.pair_unpair]
            simp [c₀, ← this]; omega
           | succ j =>
            have hrf : rootF c = 2 * (Nat.pair k₀ j + 1) := by simp [rootF, ho, hk, hj]
            have hm2 : 2 * (Nat.pair k₀ j + 1) % 2 = 0 := by omega
            have hd2 : 2 * (Nat.pair k₀ j + 1) / 2 = Nat.pair k₀ j + 1 := by omega
            simp [SL, SR, treeL, treeR, hm, hk, hrf, hm2, hd2]
         · have hrf : rootF c = 2 * (c / 2 + 1) := by simp [rootF, ho, hk]
           have hm2 : 2 * (c / 2 + 1) % 2 = 0 := by omega
           have hd2 : 2 * (c / 2 + 1) / 2 = c / 2 + 1 := by omega
           simp [SL, SR, treeL, treeR, hm, hrf, hm2, hd2]
    | c :: d :: rest =>
     have hlen : (apAS α (c :: d :: rest)).length = rest.length + 2 := by
      have hfl : ∀ (f : ℕ → ℕ) (l : List ℕ) (init : List ℕ),
       (l.foldl (fun acc i => acc ++ [f i]) init).length = init.length + l.length := by
       intro f l; induction l with
       | nil => intro init; simp
       | cons r rs ih =>
        intro init; rw [List.foldl_cons, ih]; simp; omega
      rw [apAS, hfl]; simp
     cases h1 : apAS α (c :: d :: rest) with
     | nil => rw [h1] at hlen; simp at hlen
     | cons x xs =>
      cases xs with
      | nil => rw [h1] at hlen; simp at hlen
      | cons y ys => cases rest <;> cases ys <;> rfl
   have hrootFC : Primrec rootF := by
    have hs := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
    have hs1 := (Primrec.fst.comp Primrec.unpair).comp hs
    have hs2 := (Primrec.snd.comp Primrec.unpair).comp hs
    have hoddP := prNB.comp
     (Primrec.nat_mod.comp (Primrec.id (α := ℕ)) (Primrec.const 2)) (Primrec.const 1)
    have hcaseP : Primrec (fun c : ℕ =>
     match (c / 2).unpair.2 with | 0 => 0 | j + 1 => 2 * (Nat.pair k₀ j + 1)) :=
     (Primrec.nat_casesOn hs2 (Primrec.const 0) (Primrec.nat_mul.comp (Primrec.const 2)
       (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const k₀) Primrec.snd))).to₂).of_eq
      fun c => by dsimp only [id]; cases (c / 2).unpair.2 <;> rfl
    exact (Primrec.cond hoddP Primrec.id (Primrec.cond (prNB.comp hs1 (Primrec.const k₀)) hcaseP
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hs)))).of_eq fun c => by
     dsimp only [rootF]
     by_cases h1 : c % 2 = 1
     · simp [h1]
     · have hb1 : Nat.beq (c % 2) 1 = false := by rw [show c % 2 = 0 by omega]; rfl
       dsimp only [id]; rw [hb1, if_neg h1]; dsimp only [cond]
       by_cases h2 : (c / 2).unpair.1 = k₀
       · rw [(naBET _ _).mpr h2, if_pos h2]
       · have hb2 : Nat.beq (c / 2).unpair.1 k₀ = false := by
          cases hc : Nat.beq (c / 2).unpair.1 k₀; · rfl
          exact absurd ((naBET _ _).mp hc) h2
         rw [hb2, if_neg h2]
   have hrootBC : Primrec rootB := by
    have hs := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
    have hoddP := prNB.comp
     (Primrec.nat_mod.comp (Primrec.id (α := ℕ)) (Primrec.const 2)) (Primrec.const 1)
    have hsuccP : Primrec₂ (fun (_ s : ℕ) =>
     if s.unpair.1 = k₀ then 2 * Nat.pair k₀ (s.unpair.2 + 1) else 2 * s) := by
     have h1 : Primrec (fun p : ℕ × ℕ =>
      if p.2.unpair.1 = k₀ then 2 * Nat.pair k₀ (p.2.unpair.2 + 1) else 2 * p.2) :=
      (Primrec.cond (prNB.comp ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd)
       (Primrec.const k₀))
       (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const k₀)
        (Primrec.succ.comp ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd))))
       (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun ⟨_, u⟩ => by
       dsimp only
       by_cases hu : u.unpair.1 = k₀
       · simp [hu]
       · have hb : Nat.beq u.unpair.1 k₀ = false := by
          cases hc : Nat.beq u.unpair.1 k₀; · rfl
          exact absurd ((naBET _ _).mp hc) hu
         simp [hu, hb]
     exact h1.to₂
    have hcaseP : Primrec (fun c : ℕ => match c / 2 with
     | 0 => 2 * Nat.pair k₀ 0
     | u + 1 => if u.unpair.1 = k₀ then 2 * Nat.pair k₀ (u.unpair.2 + 1) else 2 * u) :=
     (Primrec.nat_casesOn hs (Primrec.const (2 * Nat.pair k₀ 0)) hsuccP).of_eq fun c => by
      dsimp only [id]; cases c / 2 <;> rfl
    exact (Primrec.cond hoddP Primrec.id hcaseP).of_eq fun c => by
     dsimp only [rootB]
     by_cases h1 : c % 2 = 1
     · simp [h1]
     · dsimp only [id]; rw [if_neg h1, show c % 2 = 0 by omega]; rfl
   have hαC : Computable (fun p : List ℕ × ℕ => (α p.1 p.2, (α p.1).symm p.2)) := by
    have h1br : Computable (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) =>
     if Nat.beq q.2.1 c₀ then (eG q.1.2, eG.symm q.1.2) else (q.1.2, q.1.2)) :=
     (Computable.cond (prNB.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.const c₀))
      (heGC.comp (Computable.snd.comp Computable.fst))
      (Computable.pair (Computable.snd.comp Computable.fst)
       (Computable.snd.comp Computable.fst))).of_eq fun q => by
      cases Nat.beq q.2.1 c₀ <;> rfl
    have h1 : Computable (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) =>
     match q.2.2 with
     | [] => if Nat.beq q.2.1 c₀ then (eG q.1.2, eG.symm q.1.2) else (q.1.2, q.1.2)
     | _ :: _ => (q.1.2, q.1.2)) :=
     (coLCO (Computable.snd.comp Computable.snd) h1br
      (Computable.pair ((Computable.snd.comp Computable.fst).comp Computable.fst)
       ((Computable.snd.comp Computable.fst).comp Computable.fst)).to₂).of_eq
      fun ⟨_, _, l⟩ => by cases l <;> rfl
    exact (coLCO Computable.fst (Computable.pair (hrootFC.to_comp.comp Computable.snd)
      (hrootBC.to_comp.comp Computable.snd)) h1.to₂).of_eq fun ⟨l, a⟩ => by
     match l with
     | [] => rfl | _ :: _ :: _ => rfl
     | [c] => dsimp only [α]; cases Nat.beq c c₀ <;> rfl
   rcases trHCO α hpres with ⟨φ, hφ, hφC⟩
   rcases hφC hαC with ⟨cPhi, hcPhi⟩
   exact ⟨treeHomeo SL, treeHomeo SR, φ, by simp only [Nat.unpair_pair]; exact hidxLS n,
    by simp only [Nat.unpair_pair]; exact hidxRS n,
    ⟨cPhi, hcPhi⟩, hφ⟩
 · rintro ⟨f₁, f₂, φ, hf₁, hf₂, _, hconj⟩; simp only [Nat.unpair_pair] at hf₁ hf₂
   have he1 : f₁ = treeHomeo SL := hdef_unique hf₁ (hidxLS n)
   have he2 : f₂ = treeHomeo SR := hdef_unique hf₂ (hidxRS n)
   rcases isOTH hSL hSR ⟨φ, he1 ▸ he2 ▸ hconj⟩ with ⟨ψ, hroot, hbij, hpref⟩
   have h0R : SR [0] = true := rfl
   rcases hbij.surjOn (show [0] ∈ {v | SR v = true} from h0R) with ⟨u, hu, hψu⟩
   have hu1 : ∃ c, u = [c] ∧ c % 2 = 0 := by
    match u with
    | [] => rw [hroot] at hψu; simp at hψu
    | [c] => exact ⟨c, rfl, (naBET _ _).mp hu⟩
    | [c, d] =>
     have hmc : SL [c] = true := hSL.2 [c] d hu
     have hp1 : ψ [c] <+: [0] := hψu ▸ (hpref [c] hmc [c, d] hu).mp ⟨[d], rfl⟩
     rcases hp1 with ⟨tl, htl⟩
     have hl := congrArg List.length htl
     cases hψc : ψ [c] with
     | nil =>
      have := hbij.injOn hSL.1 hmc (hroot.trans hψc.symm); simp at this
     | cons x xs =>
      rw [hψc] at htl hl
      cases xs with
      | nil =>
       cases tl with
       | nil =>
        rw [List.append_nil] at htl
        have := hbij.injOn hmc hu ((hψc.trans htl).trans hψu.symm); simp at this
       | cons _ _ => simp at hl
      | cons _ _ => simp at hl
    | _ :: _ :: _ :: _ => simp [SL, treeL] at hu
   rcases hu1 with ⟨c, rfl, hce⟩
   have hpreG : ∀ m : ℕ, ∃ d : ℕ, SL [c, 2 * d] = true ∧ ψ [c, 2 * d] = [0, 2 * m] := fun m => by
    have hmR : SR [0, 2 * m] = true := by simp [SR, treeR]
    rcases hbij.surjOn (show [0, 2 * m] ∈ {v | SR v = true} from hmR) with ⟨w, hw, hψw⟩
    have hcw : [c] <+: w := (hpref [c] hu w hw).mpr (by rw [hψu, hψw]; exact ⟨[2 * m], rfl⟩)
    match w with
    | [] => simp at hcw
    | [c'] =>
     have hcc : c' = c := by simpa [eq_comm] using hcw
     subst hcc; rw [hψu] at hψw; simp at hψw
    | [c', d'] =>
     have hcc : c' = c := by simpa [eq_comm] using hcw
     subst hcc
     have hd' : d' % 2 = 0 := by
      change (Nat.beq (c' % 2) 0 && Nat.beq (d' % 2) 0 && _) = true at hw
      simp only [Bool.and_eq_true] at hw; exact (naBET _ _).mp hw.1.2
     have hdeq : 2 * (d' / 2) = d' := by omega
     exact ⟨d' / 2, hdeq.symm ▸ hw, hdeq.symm ▸ hψw⟩
    | _ :: _ :: _ :: _ => simp [SL, treeL] at hw
   choose dg hdg hψdg using hpreG
   have hdg_inj : Function.Injective dg := fun m₁ m₂ h => by
    have := (hψdg m₁).symm.trans ((congrArg (fun d => ψ [c, 2 * d]) h).trans (hψdg m₂))
    have : 2 * m₁ = 2 * m₂ := by simpa using this
    omega
   have hinf : {m | grandOk n (c / 2).unpair.1 m = true}.Infinite :=
    Set.infinite_of_injective_forall_mem hdg_inj fun m => by
     have := hdg m
     simp only [SL, treeL, hce, Nat.beq_refl, show (2 * dg m) % 2 = 0 by omega,
      show 2 * dg m / 2 = dg m by omega, Bool.true_and] at this
     exact this
   refine ⟨(c / 2).unpair.1, fun a => ?_⟩
   rcases (hgrand_iff n (c / 2).unpair.1).mp hinf a with ⟨w, hw⟩
   exact ⟨w, (hbiff _).mpr hw⟩

/-- Strict gap between effective and topological conjugacy of computable Cantor dynamics: every
computably conjugate pair belongs to `EffectiveCantorIso`, and there exist two uniformly
`16`-Lipschitz, asymptotically fixed, zero-entropy computable Cantor homeomorphisms that are
topologically conjugate in `Homeo({0, 1}^Nat)` yet possess no computable conjugating
homeomorphism. -/
theorem exists_conjugate_not_computably_conjugate :
    (∀ p : ℕ, EffectiveCantorComputableIso p → EffectiveCantorIso p) ∧
      ∃ (e₁ e₂ : ℕ) (S₁ S₂ : List ℕ → Bool),
        IsEvenChildTree S₁ ∧ IsEvenChildTree S₂ ∧
        DefinesCantorHomeo (decodeOracle e₁) (treeHomeo S₁) ∧
        DefinesCantorHomeo (decodeOracle e₂) (treeHomeo S₂) ∧
        EffectiveCantorIso (Nat.pair e₁ e₂) ∧
        ¬EffectiveCantorComputableIso (Nat.pair e₁ e₂) := by
 have hsub : ∀ p, EffectiveCantorComputableIso p → EffectiveCantorIso p :=
  fun _ ⟨f₁, f₂, φ, h₁, h₂, _, hc⟩ => ⟨f₁, f₂, h₁, h₂, φ, hc⟩
 have harith : IsArithmetical EffectiveCantorComputableIso := by
  rcases isS0E with ⟨R, hR, hiff⟩
  rcases coPIB.mp hR with ⟨b, hb, hbiff⟩
  let R0 : List ℕ → Prop := fun l =>
   b (((((l[3]?).getD 0), ((l[2]?).getD 0)), (((l[1]?).getD 0), ((l[0]?).getD 0)))) = true
  have hg : ∀ i : ℕ, Primrec (fun l : List ℕ => (l[i]?).getD 0) := fun i =>
   Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const i))
    (Primrec.const 0)
  have hR0 : ComputablePred R0 := coPIB.mpr ⟨_, hb.comp (Computable.pair
    (Computable.pair (hg 3).to_comp (hg 2).to_comp)
    (Computable.pair (hg 1).to_comp (hg 0).to_comp)), fun _ => Iff.rfl⟩
  have h1 := IsArithmeticalRel.ex (IsArithmeticalRel.comp (k := 4) hR0)
  have h2 := IsArithmeticalRel.neg (IsArithmeticalRel.ex (IsArithmeticalRel.neg h1))
  have h3 := IsArithmeticalRel.ex h2
  have heq : (fun v : Fin 1 → ℕ => EffectiveCantorComputableIso (v 0)) =
   fun v : Fin 1 → ℕ => ∃ k, ¬∃ a, ¬∃ w,
    R0 (List.ofFn (Fin.cons w (Fin.cons a (Fin.cons k v)))) := by
   funext v
   simp only [hiff (v 0), R0, hbiff, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
   exact propext ⟨fun ⟨k, hk⟩ => ⟨k, fun ⟨a, ha⟩ => let ⟨w, hw⟩ := hk a; ha ⟨w, hw⟩⟩,
    fun ⟨k, hk⟩ => ⟨k, fun a => by_contra fun hn => hk ⟨a, hn⟩⟩⟩
  rw [IsArithmetical, heq]; exact h3
 have hnotEq : ∃ p, EffectiveCantorIso p ∧ ¬EffectiveCantorComputableIso p := by
  by_contra hall; push Not at hall
  have heq : EffectiveCantorIso = EffectiveCantorComputableIso :=
   funext fun p => propext ⟨hall p, hsub p⟩
  exact effectiveCantorIso_not_pi11_delta11_arithmetical.2.2 (heq ▸ harith)
 refine ⟨hsub, ?_⟩
 rcases effectiveCantorIso_sigma11_oneOne_hard effectiveCantorIso_sigma11_complete.1 with
  ⟨g, hgP, _, htrees, hiff, _⟩
 have hnotSub : ∃ n, EffectiveCantorIso (g n) ∧ ¬EffectiveCantorComputableIso (g n) := by
  by_contra hall; push Not at hall
  have hred : ManyOneReducible EffectiveCantorIso EffectiveCantorComputableIso :=
   ⟨g, hgP.to_comp, fun n => ⟨fun hn => hall n ((hiff n).mp hn),
    fun hc => (hiff n).mpr (hsub _ hc)⟩⟩
  exact effectiveCantorIso_not_pi11_delta11_arithmetical.1 (isP1O hred (isD1O1 harith).2)
 rcases hnotSub with ⟨n, hiso, hncomp⟩
 rcases htrees n with ⟨S₁, S₂, hS₁, hS₂, hd₁, hd₂⟩
 exact ⟨(g n).unpair.1, (g n).unpair.2, S₁, S₂, hS₁, hS₂, hd₁, hd₂,
  by rwa [Nat.pair_unpair], by rwa [Nat.pair_unpair]⟩

end Mathoverflow371102

end
