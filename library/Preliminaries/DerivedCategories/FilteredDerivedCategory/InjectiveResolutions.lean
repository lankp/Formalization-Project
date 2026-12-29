/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/FilteredDerivedCategory/InjectiveResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The filtered derived category and filtered injective resolutions

Let `𝒜` be an abelian category with enough injectives. Every bounded below filtered complex with
finite filtrations has a filtered injective resolution, a filtered quasi-isomorphism to a bounded
below complex of filtered injective objects, and the underlying complex of a complex of filtered
injective objects is a complex of injective objects.

For an additive functor `T : 𝒜 ⥤ ℬ` the filtered right derived functor of a
filtered complex `K^•` is computed by `T(I^•)`, filtered by the `T(F^p I^•)`, for any filtered
injective resolution `K^• ⟶ I^•`. The spectral sequence of this filtered complex
([Stacks, Tag 012M]) has `E_1^{p,q} = H^{p+q}(gr^p T(I^•)) = H^{p+q}(T(gr^p I^•))`, which is
`R^{p+q}T(gr^p K^•)` because `gr^p K^• ⟶ gr^p I^•` is an injective resolution; the filtration of
`T(I^•)` being finite in each degree, the spectral sequence is bounded and converges to
`H^*(T(I^•)) = R^*T(K^•)` ([Stacks, Tag 012W]). This is [Stacks, Tag 015W].

## Main definitions

* `CategoryTheory.FilteredObject.mapOfMono`: the image of a filtered object under a functor
  sending the inclusions of the filtration steps to monomorphisms.

## Implementation notes

*`T` is additive.* The source assumes `T` left exact; only additivity is used, since for a
complex `I^•` of filtered injective objects the inclusions `F^p I^n ⟶ I^n` and the sequences
`0 → F^{p+1} I^n → F^p I^n → gr^p I^n → 0` are split, and additive functors preserve split
monomorphisms and split short exact sequences. The filtered complex `T(I^•)` filtered by
`T(F^p I^•)` is therefore a filtered complex with `gr^p T(I^•) ≅ T(gr^p I^•)`, and it stands in
for `T_ext(I^•)` of [Stacks, Tag 05U0], to which it is isomorphic.

*Functoriality.* A morphism `f : K^• ⟶ L^•` lifts, up to filtered homotopy, to a morphism
`γ : I^• ⟶ J^•` of filtered injective resolutions ([Stacks, Tag 05TY]); `T(γ)` induces a morphism
of spectral sequences ([Stacks, Tag 012O]), which on the pages `E_r`, `r ≥ 1`, depends only on
`f`, since filtered homotopic maps induce the same maps there. This gives the functoriality, the
compatibility with composition and the independence of the choice of resolution.

*The spectral sequence is presented by its pages.* As in [Stacks, Tag 012M] and
[Stacks, Tag 012W], the spectral sequence is pinned by isomorphisms of its pages with the
quotients `Z_r^{p,q}/D_r^{p,q}` of subobjects of `T(I^n)` and by the compatibility of its
differentials with the differential of `T(I^•)`; `R^nT(X)` for a bounded below complex `X` is the
`n`-th cohomology of `RT(X) ∈ D⁺(ℬ)`.

## References

* [Stacks Project, Tag 015Q](https://stacks.math.columbia.edu/tag/015Q)
* [Stacks Project, Tag 015W](https://stacks.math.columbia.edu/tag/015W)
* [Stacks Project, Tag 015T](https://stacks.math.columbia.edu/tag/015T)
* [Stacks Project, Tag 05TW](https://stacks.math.columbia.edu/tag/05TW)
* [Stacks Project, Tag 05TY](https://stacks.math.columbia.edu/tag/05TY)
* [Stacks Project, Tag 05U0](https://stacks.math.columbia.edu/tag/05U0)
* [Stacks Project, Tag 05U2](https://stacks.math.columbia.edu/tag/05U2)
* [Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [Stacks Project, Tag 012O](https://stacks.math.columbia.edu/tag/012O)
* [Stacks Project, Tag 012W](https://stacks.math.columbia.edu/tag/012W)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v v' u u' w w'

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {I : Type*} [Category* I]

/-- The image `G(A)` of a filtered object `A` under a functor `G` which sends each inclusion
`F^i A ⟶ A` to a monomorphism: the object `G(A.X)` filtered by the subobjects `G(F^i A)`. -/
@[implicit_reducible]
def mapOfMono (G : C ⥤ D) (A : FilteredObject C I)
    (h : ∀ i, Mono (G.map (A.filtration.ι.app i))) : FilteredObject D I where
  X := G.obj A.X
  filtration := ⟨{
    obj i := MonoOver.mk (G.map (A.filtration.ι.app i))
    map f := MonoOver.homMk (G.map (A.filtration.step f)) (by
      simp [← G.map_comp])
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }⟩

variable (G : C ⥤ D) (A : FilteredObject C I) (h : ∀ i, Mono (G.map (A.filtration.ι.app i)))

/-- The underlying object of `G(A)` is `G` of the underlying object of `A`. -/
@[simp] lemma mapOfMono_X : (A.mapOfMono G h).X = G.obj A.X := rfl
/-- The inclusion of the `i`-th step of `G(A)` is `G` of the inclusion `F^i A ⟶ A`. -/
@[simp] lemma mapOfMono_filtration_ι_app (i : I) :
    (A.mapOfMono G h).filtration.ι.app i = G.map (A.filtration.ι.app i) := rfl
/-- The steps of `G(A)` are `G` of the steps of `A`. -/
@[simp] lemma mapOfMono_filtration_step {i j : I} (f : i ⟶ j) :
    (A.mapOfMono G h).filtration.step f = G.map (A.filtration.step f) := rfl

end CategoryTheory.FilteredObject

namespace CochainComplex

section

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (T : A ⥤ B) [T.Additive]

/-- An additive functor `T` preserves the cokernel of a monomorphism `f : X ⟶ Y` of cochain
complexes whose source has injective terms: in each degree `0 → X^n → Y^n → Coker(f)^n → 0` is
short exact with `X^n` injective, hence split, and `T` preserves split short exact sequences. -/
noncomputable def cokernelMapIsoOfInjective {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f]
    (hX : ∀ n, Injective (X.X n)) :
    cokernel ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≅
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cokernel f) := by
  let S : ShortComplex (CochainComplex A ℤ) := ShortComplex.mk f (cokernel.π f) (by simp)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have hS' : (S.map (T.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
    have hn : (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).ShortExact :=
      hS.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    have : Injective (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).X₁ := hX n
    exact (hn.splittingOfInjective.map T).shortExact
  have := hS'.epi_g
  exact (hS'.exact.gIsCokernel).coconePointUniqueUpToIso (cokernelIsCokernel _) |>.symm

end

end CochainComplex
