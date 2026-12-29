/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Mittag-Leffler systems and modules

## Main definitions

* `CategoryTheory.Functor.IsMittagLefflerSystem`: a system of finitely presented modules whose dual
  inverse systems are Mittag-Leffler.
* `Dominates`: `g` dominates `f` if `ker(f ⊗ N) ⊆ ker(g ⊗ N)` for all modules `N`.
* `DominateEachOther`: `f` and `g` dominate each other.
* `IsMittagLeffler`: every map from a finitely presented module to `M` dominates and is dominated by
  a map to a finitely presented module.
* `Module.IsMittagLefflerKerEq`: the same with one universe and equality of the kernels.

## References

* [Stacks Project, Tag 059A](https://stacks.math.columbia.edu/tag/059A)
* [Stacks Project, Tag 059F](https://stacks.math.columbia.edu/tag/059F)
-/

@[expose] public section

universe u v w w'



open CategoryTheory



namespace CategoryTheory.Functor

/-- **Stacks 059A.** A diagram `F : J ⥤ ModuleCat R` of `R`-modules, thought of as a directed
system `(M i, f i j)`, is a *Mittag-Leffler system* if every `M i` is an `R`-module of finite
presentation and if for every `R`-module `N` the inverse system of dual modules
`(Hom_R(M i, N), Hom_R(f i j, N))`, that is `F.op ⋙ yoneda.obj N`, satisfies the Mittag-Leffler
condition. -/
@[stacks 059A]
public def IsMittagLefflerSystem {R : Type u} [Ring R] {J : Type w} [Category.{w'} J]
    (F : J ⥤ ModuleCat.{v} R) : Prop :=
  (∀ j, Module.FinitePresentation R (F.obj j)) ∧
    ∀ N : ModuleCat.{v} R, (F.op ⋙ yoneda.obj N).IsMittagLeffler

end CategoryTheory.Functor

end

@[expose] public section

universe uR uP uM uQ uN

/-- (Stacks 10.88.2, tag 059B.) Let `f : P → M` and `g : P → Q` be two
`R`-linear maps with common source. We say `g` *dominates* `f` if for every
`R`-module `N`, `Ker(f ⊗_R id_N) ⊆ Ker(g ⊗_R id_N)` as submodules of
`P ⊗_R N`. The test module `N` is universe-polymorphic via the explicit
universe parameter `uN`, so the predicate captures the Stacks quantification
"for every `R`-module `N`". -/
def Dominates {R : Type uR} [CommRing R]
    {P : Type uP} {M : Type uM} {Q : Type uQ}
    [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] M) (g : P →ₗ[R] Q) : Prop :=
  ∀ (N : Type uN) [AddCommGroup N] [Module R N],
    LinearMap.ker (TensorProduct.map f (LinearMap.id : N →ₗ[R] N)) ≤
      LinearMap.ker (TensorProduct.map g (LinearMap.id : N →ₗ[R] N))

/-- Two `R`-linear maps `f : P → M` and `g : P → Q` with common source
*dominate each other* if each dominates the other. Equivalently, for every
`R`-module `N` the kernels of `f ⊗_R id_N` and `g ⊗_R id_N` are equal as
submodules of `P ⊗_R N`. This is the relation used in Stacks Proposition
10.88.6 (tag 059E), condition (1). -/
def DominateEachOther {R : Type uR} [CommRing R]
    {P : Type uP} {M : Type uM} {Q : Type uQ}
    [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] M) (g : P →ₗ[R] Q) : Prop :=
  Dominates.{uR, uP, uM, uQ, uN} f g ∧ Dominates.{uR, uP, uQ, uM, uN} g f

/-- (Stacks 10.88.7, tag 059F.) An `R`-module `M` is *Mittag-Leffler* if for
every finitely presented `R`-module `P` and every `R`-linear map `f : P → M`,
there exists a finitely presented `R`-module `Q` and an `R`-linear map
`g : P → Q` such that `f` and `g` dominate each other.

This is condition (1) of Stacks Proposition 10.88.6 (tag 059E), which is
equivalent to the other four conditions in that proposition. We choose this
condition because it is intrinsic to `M` and does not depend on any auxiliary
choice of a directed system writing `M` as a colimit of finitely presented
modules.

The universe parameters `uP`, `uQ`, `uN` are independent of `uR`, `uM`, so
"for every finitely presented `R`-module `P`", "there exists ... `Q`", and
"for every test module `N`" each range over their own arbitrary universe,
matching the Stacks quantifications. -/
@[stacks 059F]
def IsMittagLeffler (R : Type uR) [CommRing R] (M : Type uM)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (P : Type uP) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
    (f : P →ₗ[R] M),
    ∃ (Q : Type uQ) (_ : AddCommGroup Q) (_ : Module R Q)
      (_ : Module.FinitePresentation R Q)
      (g : P →ₗ[R] Q),
      DominateEachOther.{uR, uP, uM, uQ, uN} f g

/-- Characterization of `IsMittagLeffler` directly in terms of condition (1) of
Stacks Proposition 10.88.6 (tag 059E): for every finitely presented `R`-module
`P` and module map `f : P → M`, there exists a finitely presented `R`-module
`Q` and module map `g : P → Q` such that for every `R`-module `N` the kernels
of `f ⊗_R id_N` and `g ⊗_R id_N` coincide. -/
theorem isMittagLeffler_def_iff (R : Type uR) [CommRing R]
    (M : Type uM) [AddCommGroup M] [Module R M] :
    IsMittagLeffler.{uR, uP, uM, uQ, uN} R M ↔
      ∀ (P : Type uP) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M),
        ∃ (Q : Type uQ) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q)
          (g : P →ₗ[R] Q),
          (∀ (N : Type uN) [AddCommGroup N] [Module R N],
              LinearMap.ker
                  (TensorProduct.map f (LinearMap.id : N →ₗ[R] N)) =
                LinearMap.ker
                  (TensorProduct.map g (LinearMap.id : N →ₗ[R] N))) := by
  refine ⟨fun h P _ _ _ f ↦ ?_, fun h P _ _ _ f ↦ ?_⟩
  · obtain ⟨Q, hQa, hQm, hQfp, g, h₁, h₂⟩ := h P f
    exact ⟨Q, hQa, hQm, hQfp, g, fun N _ _ ↦ (h₁ N).antisymm (h₂ N)⟩
  · obtain ⟨Q, hQa, hQm, hQfp, g, hker⟩ := h P f
    exact ⟨Q, hQa, hQm, hQfp, g, fun N _ _ ↦ (hker N).le, fun N _ _ ↦ (hker N).ge⟩

/-- The Mittag-Leffler condition on `M` in the single-universe spelling that writes mutual
domination as equality of the kernels of `f.rTensor N` and `g.rTensor N`: for every finitely
presented `P` and every `f : P →ₗ[R] M` there is a finitely presented `Q` and a `g : P →ₗ[R] Q`
with `Ker (f ⊗ id_N) = Ker (g ⊗ id_N)` for every `R`-module `N`.

This is `IsMittagLeffler` with every quantified module in the universe of `M`, up to the
propositional identification `isMittagLeffler_def_iff`. It is an `abbrev` so that it unifies with
the condition written out, which is how the statements about Mittag-Leffler modules spell it. -/
abbrev Module.IsMittagLefflerKerEq (R : Type uR) [CommRing R] (M : Type uM) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ (P : Type uM) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
    (f : P →ₗ[R] M), ∃ (Q : Type uM) (_ : AddCommGroup Q) (_ : Module R Q)
      (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type uM) [AddCommGroup N]
        [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)

/-- The Mittag-Leffler condition transports along a linear equivalence: a witness for `e ∘ f` is
a witness for `f`, the two having the same tensored kernels. -/
public theorem Module.mittagLeffler_of_linearEquiv {R : Type uR} [CommRing R] {M N : Type uM}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (h : Module.IsMittagLefflerKerEq R N) : Module.IsMittagLefflerKerEq R M := by
  intro P _ _ _ f
  obtain ⟨Q, hQ₁, hQ₂, hQ₃, g, hg⟩ := h P ((e : M →ₗ[R] N) ∘ₗ f)
  refine ⟨Q, hQ₁, hQ₂, hQ₃, g, fun T _ _ => Eq.trans ?_ (hg T)⟩
  rw [LinearMap.rTensor_comp]
  exact (LinearEquiv.ker_comp (e.rTensor T) _).symm

/-- A map whose kernel contains the kernel of a surjection descends along that surjection. -/
public theorem LinearMap.exists_comp_eq_of_ker_le {R : Type*} [CommRing R] {X P Q : Type*}
    [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {π : X →ₗ[R] P} (hπ : Function.Surjective π) {g' : X →ₗ[R] Q}
    (h : LinearMap.ker π ≤ LinearMap.ker g') :
    ∃ g : P →ₗ[R] Q, g ∘ₗ π = g' := by
  refine ⟨(Submodule.liftQ _ g' h) ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
  ext x
  simp [LinearMap.quotKerEquivOfSurjective_symm_apply]

end
