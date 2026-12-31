/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingHomEquivNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# The bijection `Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)` is natural

Let `(C, O)` be a ringed site. The bijection `Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)` is natural
in `K`, `L`, `M ∈ D(O)`. It takes `h` to `h ⊗ 1` followed by the evaluation
`RSheafHom(L, M) ⊗ᴸ L ⟶ M`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomCounit`: the evaluation.

## Main results

* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_naturality`: the bijection is natural.
* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_apply`: the formula.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The bijection `Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)` is natural in `K`, `L` and `M`. -/
@[stacks 08J8 "naturality of the tensor-internal-Hom bijection in all three objects"]
theorem derivedCurryHomEquiv_naturality
    {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (k : K' ⟶ K) (l : L' ⟶ L) (m : M ⟶ M')
    (θ : K ⟶ ((derivedSheafHomBifunctor X).obj (op L)).obj M) :
    derivedCurryHomEquiv X K' L' M'
        (k ≫ θ ≫ (((derivedSheafHomBifunctor X).map l.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map m)) =
      (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map k).app L' ≫
          ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map l) ≫
        derivedCurryHomEquiv X K L M θ ≫ m := by
  obtain ⟨x, rfl⟩ := (derivedSheafHomGlobalSectionsEquiv X K
    (((derivedSheafHomBifunctor X).obj (op L)).obj M)).surjective θ
  have h₁ := derivedSheafHomGlobalSectionsEquiv_naturality X k
    (((derivedSheafHomBifunctor X).map l.op).app M ≫
      ((derivedSheafHomBifunctor X).obj (op L')).map m) x
  have h₂ := derivedSheafHomGlobalSectionsEquiv_naturality X
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map k).app L' ≫
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map l) m
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
      ((derivedModuleGlobalSections X).map (derivedCurryIso X K L M).hom) x)
  have h₃ := (((derivedModuleGlobalSections X).map_commSq
    ⟨(Category.assoc _ _ _).trans (derivedCurryIso_natural X k l m)⟩).map
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)).w
  rw [← h₁, derivedCurryHomEquiv_globalSections, derivedCurryHomEquiv_globalSections, ← h₂]
  exact congrArg _ (ConcreteCategory.congr_hom h₃ x)

/-- The bijection `Hom(A, RSheafHom(B, Z)) ≃ Hom(A ⊗ᴸ B, Z)` is natural in `A`. -/
@[stacks 08J8 "the tensor-internal-Hom bijection is natural in the source variable"]
theorem derivedCurryHomEquiv_naturality_source
    {A A' B Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (u : A' ⟶ A)
    (h : A ⟶ ((derivedSheafHomBifunctor X).obj (op B)).obj Z) :
    derivedCurryHomEquiv X A' B Z (u ≫ h) =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map u).app B ≫
        derivedCurryHomEquiv X A B Z h := by
  simpa using derivedCurryHomEquiv_naturality X u (𝟙 B) (𝟙 Z) h

/-- The bijection `Hom(A, RSheafHom(B, Z)) ≃ Hom(A ⊗ᴸ B, Z)` is natural in `Z`. -/
@[stacks 08J8 "the tensor-internal-Hom bijection is natural in the target variable"]
theorem derivedCurryHomEquiv_naturality_target
    {A B Z Z' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (w : Z ⟶ Z')
    (h : A ⟶ ((derivedSheafHomBifunctor X).obj (op B)).obj Z) :
    derivedCurryHomEquiv X A B Z'
        (h ≫ ((derivedSheafHomBifunctor X).obj (op B)).map w) =
      derivedCurryHomEquiv X A B Z h ≫ w := by
  simpa using derivedCurryHomEquiv_naturality X (𝟙 A) (𝟙 B) w h

/-- For `v : B' ⟶ B` and `h : A ⟶ RSheafHom(B, Z)` the bijection takes `h ≫ RSheafHom(v, Z)` to
`1 ⊗ v` followed by the morphism `A ⊗ᴸ B ⟶ Z` of `h`. -/
@[stacks 08J8 "dinaturality of the bijection of morphism groups in the internal-Hom variable"]
theorem derivedCurryHomEquiv_dinaturality
    {B B' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (A Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (v : B' ⟶ B)
    (h : A ⟶ ((derivedSheafHomBifunctor X).obj (op B)).obj Z) :
    derivedCurryHomEquiv X A B' Z
        (h ≫ ((derivedSheafHomBifunctor X).map v.op).app Z) =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj A).map v ≫
        derivedCurryHomEquiv X A B Z h := by
  simpa using derivedCurryHomEquiv_naturality X (𝟙 A) v (𝟙 Z) h

/-- The evaluation `RSheafHom(B, Z) ⊗ᴸ B ⟶ Z`: the counit of the bijection
`Hom(A, RSheafHom(B, Z)) ≃ Hom(A ⊗ᴸ B, Z)`. -/
def derivedSheafHomCounit (B Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
        (((derivedSheafHomBifunctor X).obj (op B)).obj Z)).obj B ⟶ Z :=
  derivedCurryHomEquiv X (((derivedSheafHomBifunctor X).obj (op B)).obj Z) B Z (𝟙 _)

/-- The evaluation is the image of the identity of `RSheafHom(B, Z)` under the bijection. -/
theorem derivedSheafHomCounit_eq (B Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedSheafHomCounit X B Z =
      derivedCurryHomEquiv X (((derivedSheafHomBifunctor X).obj (op B)).obj Z) B Z (𝟙 _) := by
  rw [derivedSheafHomCounit]

/-- The bijection `Hom(A, RSheafHom(B, Z)) ≃ Hom(A ⊗ᴸ B, Z)` takes `h` to `h ⊗ 1` followed by the
evaluation. -/
@[stacks 08J8 "the bijection is tensoring with the identity followed by the evaluation morphism"]
theorem derivedCurryHomEquiv_apply
    (A B Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (h : A ⟶ ((derivedSheafHomBifunctor X).obj (op B)).obj Z) :
    derivedCurryHomEquiv X A B Z h =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map h).app B ≫
        derivedSheafHomCounit X B Z := by
  rw [derivedSheafHomCounit_eq, ← derivedCurryHomEquiv_naturality_source, Category.comp_id]

end AlgebraicGeometry.RingedSite

end
