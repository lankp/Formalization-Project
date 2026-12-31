/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicSectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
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
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The stalk of a pullback

Let `p : X ⟶ Y` be a morphism of schemes and `L` a module on `Y`. The stalk of `p^*L` at `x` is the
base change of `L_{p(x)}` along `𝒪_{Y,p(x)} → 𝒪_{X,x}`.

## Main definitions

* `DCAG.Divisors.pullbackStalkBaseChange`: a chosen linear equivalence between the stalk of `p^*L`
  at `x` and the base change of the stalk of `L` at `p(x)` along the germ map
  `𝒪_{Y, p x} → 𝒪_{X, x}`, pinned down by `DCAG.Divisors.pullbackStalkBaseChange_germ`.
* `DCAG.Divisors.pullbackStalk`: the pullback of an element of the stalk of `L` at `p(x)`, an
  element of the stalk of `p^*L` at `x`: the element `1 ⊗ m` of the base change, read through
  `DCAG.Divisors.pullbackStalkBaseChange`.

## Main results

* `DCAG.Divisors.pullbackStalkBaseChange_germ`: the characterization of
  `DCAG.Divisors.pullbackStalkBaseChange`: the germ at `x` of the pullback of a section `a` of `L`
  over `V` goes to `1 ⊗ (germ of a at p(x))`.
* `DCAG.Divisors.pullbackStalk_germ`: the germ at `p(x)` of a section `a` of `L` over `V` pulls back
  to the germ at `x` of the pullback of `a`, a section of `p^*L` over `p⁻¹V`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct

universe u

namespace DCAG.Divisors

variable {X Y : Scheme.{u}}

/-- A chosen linear equivalence between the stalk of `p^*L` at `x` and the base change of the stalk
of `L` at `p(x)` along the germ map `𝒪_{Y, p x} → 𝒪_{X, x}`, pinned down by
`DCAG.Divisors.pullbackStalkBaseChange_germ`. -/
def pullbackStalkBaseChange (p : X ⟶ Y) (L : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
      (p.stalkMap x).hom.toAlgebra
    ((Scheme.Modules.pullback p).obj L).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x) ⊗[Y.presheaf.stalk (p.base x)] L.presheaf.stalk (p.base x) :=
  letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    p.toLRSHom.toShHom L x).choose

/-- The characterization of `DCAG.Divisors.pullbackStalkBaseChange`: the germ at `x` of the pullback
of a section `a` of `L` over `V` goes to `1 ⊗ (germ of a at p(x))`. -/
theorem pullbackStalkBaseChange_germ (p : X ⟶ Y) (L : Y.Modules) (x : X) (V : Y.Opens)
    (hx : p.base x ∈ V) (a : Γ(L, V)) :
    letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
      (p.stalkMap x).hom.toAlgebra
    pullbackStalkBaseChange p L x
        (((Scheme.Modules.pullback p).obj L).presheaf.germ (p ⁻¹ᵁ V) x hx
          (pullbackUnitSections p L V a)) =
      (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (p.base x)]
        L.presheaf.germ V (p.base x) hx a :=
  (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    p.toLRSHom.toShHom L x).choose_spec V hx a

/-- The pullback of an element of the stalk of `L` at `p(x)`, an element of the stalk of `p^*L` at
`x`: the element `1 ⊗ m` of the base change, read through
`DCAG.Divisors.pullbackStalkBaseChange`. -/
def pullbackStalk (p : X ⟶ Y) (L : Y.Modules) (x : X) (m : L.presheaf.stalk (p.base x)) :
    ((Scheme.Modules.pullback p).obj L).presheaf.stalk x :=
  letI : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (pullbackStalkBaseChange p L x).symm
    ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (p.base x)] m)

/-- The germ at `p(x)` of a section `a` of `L` over `V` pulls back to the germ at `x` of the
pullback of `a`, a section of `p^*L` over `p⁻¹V`. -/
theorem pullbackStalk_germ (p : X ⟶ Y) (L : Y.Modules) (x : X) (V : Y.Opens)
    (hx : p.base x ∈ V) (a : Γ(L, V)) :
    pullbackStalk p L x (L.presheaf.germ V (p.base x) hx a) =
      ((Scheme.Modules.pullback p).obj L).presheaf.germ (p ⁻¹ᵁ V) x hx
        (pullbackUnitSections p L V a) :=
  let : Algebra (Y.presheaf.stalk (p.base x)) (X.presheaf.stalk x) :=
    (p.stalkMap x).hom.toAlgebra
  (LinearEquiv.symm_apply_eq _).2 (pullbackStalkBaseChange_germ p L x V hx a).symm

end DCAG.Divisors
