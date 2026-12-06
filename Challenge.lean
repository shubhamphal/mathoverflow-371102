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

/-- The Godel encoding `encodeOracle` and decoding `decodeOracle` form an exact bijection between
`OracleCode` and `Nat`. -/
theorem decodeOracle_encodeOracle_bijection :
    (∀ c : OracleCode, decodeOracle (encodeOracle c) = c) ∧
      (∀ e : ℕ, encodeOracle (decodeOracle e) = e) := by
  sorry

/-- Exact bounded-fuel and finite-use characterization of `evalOracle`: `v in evalOracle x c n`
holds if and only if `evalOracleN k (boolPrefix x k) c n = some v` for some fuel `k`. -/
theorem mem_evalOracle_iff_evalOracleN (x : ℕ → Bool) (c : OracleCode) (n v : ℕ) :
    v ∈ evalOracle x c n ↔ ∃ k : ℕ, evalOracleN k (boolPrefix x k) c n = Option.some v := by
  sorry

/-- The universal bounded-fuel oracle evaluator `evalOracleN` is primitive recursive in the fuel,
oracle prefix, Godel code, and input. -/
theorem primrec_evalOracleN :
    Primrec (fun q : (ℕ × List Bool) × (ℕ × ℕ) =>
      evalOracleN q.1.1 q.1.2 (decodeOracle q.2.1) q.2.2) := by
  sorry

/-- Church-Turing and Kleene equivalence for `OracleCode`: the partial functions computed by
`OracleCode` on oracle `x : Nat -> Bool` are precisely the partial functions `Nat.RecursiveIn` the
single-bit query oracle of `x`. -/
theorem exists_oracleCode_iff_recursiveIn (x : ℕ → Bool) (f : ℕ →. ℕ) :
    (∃ c : OracleCode, evalOracle x c = f) ↔
      Nat.RecursiveIn {fun n : ℕ => Part.some (cond (x n) 1 0)} f := by
  sorry

/-- Automatic continuity (Brouwer-Kreisel): every total map `f : (Nat -> Bool) -> (Nat -> Bool)`
defined by an oracle machine is continuous with respect to the product topology on `{0, 1}^Nat`. -/
theorem continuous_of_definesCantorMap {c : OracleCode} {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : DefinesCantorMap c f) : Continuous f := by
  sorry

/-- An oracle machine defines a homeomorphism of `X = {0, 1}^Nat` if and only if it defines a
bijective total map `X -> X` (continuity of both the map and its inverse are automatic). -/
theorem exists_definesCantorHomeo_iff_bijective (c : OracleCode) :
    (∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool), DefinesCantorHomeo c h) ↔
      ∃ f : (ℕ → Bool) → (ℕ → Bool), DefinesCantorMap c f ∧ Function.Bijective f := by
  sorry

/-- Model-invariance of the effective Cantor isomorphism problem: the sequential one-way stream
index set `EffectiveCantorIso` and the direct Type-2 bit-oracle index set `DirectEffectiveCantorIso`
are one-one equivalent (mutually reducible by injective primitive recursive maps). -/
theorem effectiveCantorIso_oneOneEquiv_direct :
    OneOneReducible EffectiveCantorIso DirectEffectiveCantorIso ∧
      OneOneReducible DirectEffectiveCantorIso EffectiveCantorIso := by
  sorry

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

/-- Diagonal hierarchy separation: no `Sigma^1_1`-complete predicate on `Nat` belongs to
`Pi^1_1`, to the hyperarithmetical class `Delta^1_1`, or to any finite level of the arithmetical
hierarchy. -/
theorem hierarchy_separation_of_isSigma11Complete {P : ℕ → Prop} (hP : IsSigma11Complete P) :
    ¬IsPi11 P ∧ ¬IsDelta11 P ∧ ¬IsArithmetical P := by
  sorry

/-- Exact `Pi^0_2`-completeness of totality, injectivity, surjectivity, and defining a homeomorphism
for effective Cantor maps (confirming and sharpening the `Pi^0_2` index-set upper bounds). -/
theorem effectiveCantorHomeo_pi02_complete :
    IsPi02Complete EffectiveCantorTotal ∧
      IsPi02Complete EffectiveCantorInjective ∧
      IsPi02Complete EffectiveCantorSurjective ∧
      IsPi02Complete EffectiveCantorHomeo := by
  sorry

/-- The effective Cantor isomorphism index set `EffectiveCantorIso` belongs to the lightface
analytical class `Sigma^1_1`, and so does the flip-conjugacy index set `EffectiveCantorFlipIso`. -/
theorem isSigma11_effectiveCantorIso_and_flip :
    IsSigma11 EffectiveCantorIso ∧ IsSigma11 EffectiveCantorFlipIso := by
  sorry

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

/-- Sharp uniform lookahead `delta = 5` (`16`-Lipschitz regularity) of `treeHomeoMap S` for every
predicate `S : List Nat -> Bool`. -/
theorem treeHomeoMap_lookahead_five (S : List ℕ → Bool) (x y : ℕ → Bool) (k : ℕ)
    (hxy : ∀ i < k + 5, x i = y i) :
    treeHomeoMap S x k = treeHomeoMap S y k := by
  sorry

/-- `treeHomeoInvMap S` is a left inverse to `treeHomeoMap S` on `{0, 1}^Nat`. -/
theorem treeHomeoMap_left_inv (S : List ℕ → Bool) :
    Function.LeftInverse (treeHomeoInvMap S) (treeHomeoMap S) := by
  sorry

/-- `treeHomeoInvMap S` is a right inverse to `treeHomeoMap S` on `{0, 1}^Nat`. -/
theorem treeHomeoMap_right_inv (S : List ℕ → Bool) :
    Function.RightInverse (treeHomeoInvMap S) (treeHomeoMap S) := by
  sorry

/-- Continuity of `treeHomeoMap S` on `{0, 1}^Nat` with the product topology. -/
theorem continuous_treeHomeoMap (S : List ℕ → Bool) : Continuous (treeHomeoMap S) := by
  sorry

/-- Continuity of `treeHomeoInvMap S` on `{0, 1}^Nat` with the product topology. -/
theorem continuous_treeHomeoInvMap (S : List ℕ → Bool) : Continuous (treeHomeoInvMap S) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Exact characterization of the heteroclinic directed graph of `treeHomeo S`: `p ~> q` holds if
and only if `p = p_{sigma ++ [a]}` and `q = p_sigma` for some active child edge `sigma ++ [a] in
S`. -/
theorem treeHomeo_heteroclinic_iff (S : List ℕ → Bool) (p q : ℕ → Bool) :
    HasHeteroclinicOrbit (treeHomeo S) p q ↔
      ∃ (σ : List ℕ) (a : ℕ),
        S (σ ++ [a]) = true ∧ p = treeVertexPoint (σ ++ [a]) ∧ q = treeVertexPoint σ := by
  sorry

/-- Exact dynamical classification of the heteroclinic Cantor homeomorphisms `treeHomeo S`: for
all even-child rooted trees `S_1, S_2`, `treeHomeo S_1` and `treeHomeo S_2` are topologically
conjugate in `Homeo({0, 1}^Nat)` if and only if `S_1` and `S_2` are isomorphic as rooted trees. -/
theorem treeHomeo_conjugate_iff_rootedTreesIso {S₁ S₂ : List ℕ → Bool}
    (hS₁ : IsEvenChildTree S₁) (hS₂ : IsEvenChildTree S₂) :
    AreTopologicallyConjugate (treeHomeo S₁) (treeHomeo S₂) ↔ RootedTreesIso S₁ S₂ := by
  sorry

/-- Out-degree obstruction excluding inverse conjugacy: if `S_2` has at least two distinct
children at the root `[]`, then `treeHomeo S_1` is never topologically conjugate to `(treeHomeo
S_2).symm`. -/
theorem treeHomeo_not_conjugate_symm (S₁ S₂ : List ℕ → Bool) {a₁ a₂ : ℕ}
    (hne : a₁ ≠ a₂) (ha₁ : S₂ [a₁] = true) (ha₂ : S₂ [a₂] = true) :
    ¬AreTopologicallyConjugate (treeHomeo S₁) (treeHomeo S₂).symm := by
  sorry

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

/-- The Kleene-Brouwer characterization of ill-foundedness: a rooted tree `T` on `Nat` has an
infinite branch if and only if `(T, <_KB)` admits an infinite strictly descending chain. -/
theorem kleene_brouwer_illFounded_iff {T : List ℕ → Bool} (hT : IsRootedTree T) :
    HasInfiniteBranch T ↔
      ∃ c : ℕ → List ℕ, (∀ k : ℕ, T (c k) = true) ∧ ∀ k : ℕ, kbLt (c (k + 1)) (c k) = true := by
  sorry

/-- Exact `aleph_0`-replicated bisimulation dichotomy: for every rooted tree `T`, the two even-child
trees `kbLeftTree T` and `kbRightTree T` are isomorphic as rooted trees if and only if `T` has an
infinite branch. -/
theorem kbUnfold_iso_iff_hasInfiniteBranch {T : List ℕ → Bool} (hT : IsRootedTree T) :
    RootedTreesIso (kbLeftTree T) (kbRightTree T) ↔ HasInfiniteBranch T := by
  sorry

/-- Uniform effective realizability of `treeHomeo`: for every computable family of predicates `S
: Nat x List Nat -> Bool`, there is an injective primitive recursive index map `idx : Nat -> Nat`
such that `decodeOracle (idx n)` defines the Cantor homeomorphism `treeHomeo (fun u => S (n, u))`
for every `n : Nat`. -/
theorem uniform_oracleCode_for_treeHomeo {S : ℕ × List ℕ → Bool} (hS : Computable S) :
    ∃ idx : ℕ → ℕ, Primrec idx ∧ Function.Injective idx ∧
      ∀ n : ℕ, DefinesCantorHomeo (decodeOracle (idx n)) (treeHomeo (fun u => S (n, u))) := by
  sorry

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
  sorry

/-- Main theorem (resolving Ville Salo's MathOverflow question 371102): the index set
`EffectiveCantorIso` of Godel-coded pairs of oracle Turing machines defining topologically
conjugate homeomorphisms of `X = {0, 1}^Nat` is `Sigma^1_1`-complete. -/
theorem effectiveCantorIso_sigma11_complete : IsSigma11Complete EffectiveCantorIso := by
  sorry

/-- Flip-conjugacy strengthening: the index set `EffectiveCantorFlipIso` of Godel-coded pairs of
oracle machines defining flip-conjugate homeomorphisms of `X = {0, 1}^Nat` is also
`Sigma^1_1`-complete. -/
theorem effectiveCantorFlipIso_sigma11_complete : IsSigma11Complete EffectiveCantorFlipIso := by
  sorry

/-- Analytical and arithmetical non-membership: `EffectiveCantorIso` is neither `Pi^1_1`, nor
hyperarithmetical (`Delta^1_1`), nor in any finite level of the arithmetical hierarchy. -/
theorem effectiveCantorIso_not_pi11_delta11_arithmetical :
    ¬IsPi11 EffectiveCantorIso ∧
      ¬IsDelta11 EffectiveCantorIso ∧
      ¬IsArithmetical EffectiveCantorIso := by
  sorry

/-- Exact `Sigma^0_3`-completeness of the effective (computable) conjugacy problem
`EffectiveCantorComputableIso`: restricting the intertwining homeomorphism `phi` to be computable
collapses the complexity from `Sigma^1_1`-complete to the third level `Sigma^0_3` of the
arithmetical hierarchy. -/
theorem effectiveCantorComputableIso_sigma03_complete :
    IsSigma03Complete EffectiveCantorComputableIso := by
  sorry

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
  sorry

end Mathoverflow371102

end
