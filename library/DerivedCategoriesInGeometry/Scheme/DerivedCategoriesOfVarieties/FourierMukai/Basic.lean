/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/Basic.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.HomotopyLimit
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit

/-!
# Fourier-Mukai functors

Let `X` and `Y` be schemes over `S`, with projections `pr₁` and `pr₂` of `X ×_S Y`. A complex
`K ∈ D(𝒪_{X ×_S Y})` defines the functor `Φ_K : D(𝒪_X) ⟶ D(𝒪_Y)`,
`M ⟼ R pr_{2,*} (L pr_1^* M ⊗^𝐋 K)`, the *Fourier-Mukai functor* with *kernel* `K`
[Stacks, Tag 0FYQ]. It is exact.

## Main definitions

* `AlgebraicGeometry.fourierMukai`: the functor `Φ_K`.
* `AlgebraicGeometry.fourierMukaiOn`: the functor that `Φ_K` induces between two full
  subcategories, of which it maps the first into the second.

## Main results

* `AlgebraicGeometry.isTriangulated_fourierMukai`: `Φ_K` is exact.
* `AlgebraicGeometry.isTriangulated_fourierMukaiOn`: so is the induced functor between triangulated
  subcategories.

## Implementation notes

The derived categories are those of `HasDerivedCategory.standard`, for which the derived pullback is
known to be exact. Exactness refers to the commutation with the shift that each of the three
functors has: the derived pullback and the derived tensor product by K-flat resolutions
([Stacks, Tag 06YJ], [Stacks, Tag 06YU]), the direct image as a right derived functor.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-! ### Derived direct images and tensor products on ringed spaces -/

section Factors

variable {X' Y' : RingedSpace.{u, u}} (h : X' ⟶ Y')

/-- The derived direct image along a morphism of ringed spaces commutes with the shift, as a right
derived functor along a class of morphisms stable under the shift. -/
local instance instCommShiftDerivedPushforward : (derivedPushforward h).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (derivedPushforward h) (derivedPushforwardUnit h)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X')) (ComplexShape.up ℤ)) ℤ

/-- The derived direct image along a morphism of ringed spaces is exact. -/
local instance isTriangulated_derivedPushforward : (derivedPushforward h).IsTriangulated := by
  have _ := SheafOfModules.isGrothendieckAbelianU (structureSheafRing X')
  exact DCAG.Injectives.rightDerivedFunctor_isTriangulated (modulePushforward h)
    (derivedPushforward h) (derivedPushforwardUnit h)

variable (Z : RingedSpace.{u, u}) (K : DerivedModules Z.sheaf)

/-- `- ⊗^𝐋 K` commutes with the shift ([Stacks, Tag 06YU]). -/
local instance instCommShiftTensorRight :
    ((derivedTensorProductFunctor Z.sheaf).flip.obj K).CommShift ℤ :=
  (canonicalDerivedTensorProduct Z.sheaf).commShiftLeft K

/-- `- ⊗^𝐋 K` is exact ([Stacks, Tag 06YU]). -/
local instance isTriangulated_tensorRight :
    ((derivedTensorProductFunctor Z.sheaf).flip.obj K).IsTriangulated :=
  (canonicalDerivedTensorProduct Z.sheaf).exact_left K

end Factors

/-! ### The Fourier-Mukai functor -/

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- `L pr_1^* : D(𝒪_X) ⟶ D(𝒪_{X ×_S Y})`, the derived pullback along the first projection. An
abbreviation, so that the lemmas on derived pullbacks apply. -/
abbrev fourierMukaiPullback :
    DerivedCategory X.Modules ⥤ DerivedCategory (Limits.pullback f g).Modules :=
  derivedPullback (Limits.pullback.fst f g).toLRSHom.toShHom

/-- `R pr_{2,*} : D(𝒪_{X ×_S Y}) ⟶ D(𝒪_Y)`, the derived direct image along the second projection. An
abbreviation, so that the lemmas on derived direct images apply. -/
abbrev fourierMukaiPushforward :
    DerivedCategory (Limits.pullback f g).Modules ⥤ DerivedCategory Y.Modules :=
  derivedPushforward (Limits.pullback.snd f g).toLRSHom.toShHom

/-- `- ⊗^𝐋 K` on `D(𝒪_{X ×_S Y})`. An abbreviation, so that the lemmas on derived tensor products
apply. -/
abbrev fourierMukaiTensor (K : DerivedCategory (Limits.pullback f g).Modules) :
    DerivedCategory (Limits.pullback f g).Modules ⥤
      DerivedCategory (Limits.pullback f g).Modules :=
  (derivedTensorProductFunctor (Limits.pullback f g).toRingedSpace.sheaf).flip.obj K

/-! ### The three functors commute with the shift and are exact -/

/-- `L pr_1^*` commutes with the shift ([Stacks, Tag 06YJ]). -/
local instance instCommShiftFourierMukaiPullback : (fourierMukaiPullback f g).CommShift ℤ :=
  DCAG.Cohomology.KFlatDerivedPullback.instCommShiftDerivedPullback
    (f := (Limits.pullback.fst f g).toLRSHom.toShHom)

/-- `L pr_1^*` is exact ([Stacks, Tag 06YJ]). -/
local instance isTriangulated_fourierMukaiPullback : (fourierMukaiPullback f g).IsTriangulated :=
  DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated
    (f := (Limits.pullback.fst f g).toLRSHom.toShHom)

/-- `R pr_{2,*}` commutes with the shift. -/
local instance instCommShiftFourierMukaiPushforward : (fourierMukaiPushforward f g).CommShift ℤ :=
  instCommShiftDerivedPushforward (Limits.pullback.snd f g).toLRSHom.toShHom

/-- `R pr_{2,*}` is exact. -/
local instance isTriangulated_fourierMukaiPushforward :
    (fourierMukaiPushforward f g).IsTriangulated :=
  isTriangulated_derivedPushforward (Limits.pullback.snd f g).toLRSHom.toShHom

/-- `- ⊗^𝐋 K` commutes with the shift ([Stacks, Tag 06YU]). -/
local instance instCommShiftFourierMukaiTensor
    (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukaiTensor f g K).CommShift ℤ :=
  instCommShiftTensorRight (Limits.pullback f g).toRingedSpace K

/-- `- ⊗^𝐋 K` is exact ([Stacks, Tag 06YU]). -/
local instance isTriangulated_fourierMukaiTensor
    (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukaiTensor f g K).IsTriangulated :=
  isTriangulated_tensorRight (Limits.pullback f g).toRingedSpace K

/-- The Fourier-Mukai functor `Φ_K : D(𝒪_X) ⟶ D(𝒪_Y)` of a complex `K` on `X ×_S Y`, that is
`M ⟼ R pr_{2,*}(L pr_1^* M ⊗^𝐋 K)` [Stacks, Tag 0FYQ]. -/
@[stacks 0FYQ "the Fourier-Mukai functor"]
def fourierMukai (K : DerivedCategory (Limits.pullback f g).Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
  fourierMukaiPullback f g ⋙ fourierMukaiTensor f g K ⋙ fourierMukaiPushforward f g

/-- `K' ⟼ R pr_{2,*}(K' ⊗^𝐋 K)` commutes with the shift. -/
instance instCommShiftFourierMukaiTensorComp
    (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukaiTensor f g K ⋙ fourierMukaiPushforward f g).CommShift ℤ :=
  Functor.CommShift.comp (F := fourierMukaiTensor f g K) (G := fourierMukaiPushforward f g)

/-- `K' ⟼ R pr_{2,*}(K' ⊗^𝐋 K)` is exact. -/
instance isTriangulated_fourierMukaiTensor_comp
    (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukaiTensor f g K ⋙ fourierMukaiPushforward f g).IsTriangulated :=
  Functor.IsTriangulated.instComp (F := fourierMukaiTensor f g K)
    (G := fourierMukaiPushforward f g)

/-- The Fourier-Mukai functor commutes with the shift. -/
instance instCommShiftFourierMukai (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukai f g K).CommShift ℤ :=
  Functor.CommShift.comp (F := fourierMukaiPullback f g)
    (G := fourierMukaiTensor f g K ⋙ fourierMukaiPushforward f g)

/-- The Fourier-Mukai functor is an exact functor of triangulated categories [Stacks, Tag 0FYQ]. -/
@[stacks 0FYQ "exactness of the Fourier-Mukai functor"]
instance isTriangulated_fourierMukai (K : DerivedCategory (Limits.pullback f g).Modules) :
    (fourierMukai f g K).IsTriangulated :=
  Functor.IsTriangulated.instComp (F := fourierMukaiPullback f g)
    (G := fourierMukaiTensor f g K ⋙ fourierMukaiPushforward f g)

/-! ### The induced functor on a preserved pair of full subcategories -/

/-- If `Φ_K` maps the objects of `D(𝒪_X)` with property `P` to objects of `D(𝒪_Y)` with property
`Q`, it induces a functor between the full subcategories, also called a Fourier-Mukai functor
[Stacks, Tag 0FYQ]. Examples of `P` and `Q` are quasi-coherent cohomology, perfect, and bounded
coherent cohomology. -/
@[stacks 0FYQ "the induced functor on a preserved pair of full subcategories"]
def fourierMukaiOn (K : DerivedCategory (Limits.pullback f g).Modules)
    (P : ObjectProperty (DerivedCategory X.Modules))
    (Q : ObjectProperty (DerivedCategory Y.Modules))
    (h : ∀ M : P.FullSubcategory, Q ((fourierMukai f g K).obj M.obj)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ fourierMukai f g K) h

section Restricted

variable (K : DerivedCategory (Limits.pullback f g).Modules)
  (P : ObjectProperty (DerivedCategory X.Modules))
  (Q : ObjectProperty (DerivedCategory Y.Modules)) [P.IsTriangulated] [Q.IsTriangulated]
  (h : ∀ M : P.FullSubcategory, Q ((fourierMukai f g K).obj M.obj))

/-- The induced functor between triangulated subcategories commutes with the shift. -/
instance instCommShiftFourierMukaiOn : (fourierMukaiOn f g K P Q h).CommShift ℤ :=
  inferInstanceAs ((Q.lift (P.ι ⋙ fourierMukai f g K) h).CommShift ℤ)

/-- The induced functor between triangulated subcategories is exact [Stacks, Tag 0FYQ]. -/
@[stacks 0FYQ "exactness of the induced functor"]
instance isTriangulated_fourierMukaiOn : (fourierMukaiOn f g K P Q h).IsTriangulated :=
  inferInstanceAs ((Q.lift (P.ι ⋙ fourierMukai f g K) h).IsTriangulated)

end Restricted

end AlgebraicGeometry
