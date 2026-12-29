/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedPullbackTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.ModulesOnSites.ExtendScalarsCentral
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import SchemeTheory.ConstructionsOfSchemes.EilenbergWatts.DevissageNatTrans

/-!
# Stacks 07A4 on affine representables, against the associated module

Let `g : U' ⟶ U` be a morphism of objects of the big fppf site with affine underlying schemes, with
map of rings of global functions `A ⟶ A'`. The isomorphism of Stacks 07A4 for `g`, the affine
base change isomorphism `Lg^* Φ_A ≅ Φ_{A'}(- ⊗ᴸ_A A')` and the isomorphisms
`Φ(-) ⊗ᴸ Φ(-) ≅ Φ(- ⊗ᴸ -)` are compatible with the base change isomorphism of Stacks 068I, up to a
unit of `A'`.

## Main results

* `ModuleCat.ExtendScalars.exists_bifunctor_app_eq_smul`: a natural endomorphism of
  `(M, N) ↦ (A' ⊗_A M) ⊗_{A'} (A' ⊗_A N)` is multiplication by an element of `A'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace ModuleCat.ExtendScalars

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- `(B ⊗_A M) ⊗_B (B ⊗_A N)`, as a bifunctor in the `A`-modules `M` and `N`. -/
abbrev tensorBifunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  ModuleCat.extendScalars.{u, u, u} f ⋙ curriedTensor (ModuleCat.{u} B) ⋙
    (Functor.whiskeringLeft _ _ _).obj (ModuleCat.extendScalars.{u, u, u} f)

/-- `(B ⊗_A A) ⊗_B (B ⊗_A N) ≅ B ⊗_A N`, naturally in `N`. -/
def tensorBifunctorUnitIso (N : ModuleCat.{u} A) :
    ((tensorBifunctor f).obj (ModuleCat.of A A)).obj N ≅ (ModuleCat.extendScalars f).obj N :=
  Functor.Monoidal.μIso (ModuleCat.extendScalars.{u, u, u} f) (ModuleCat.of A A) N ≪≫
    (ModuleCat.extendScalars.{u, u, u} f).mapIso (λ_ N)

/-- `tensorBifunctorUnitIso` is natural in `N`. -/
theorem tensorBifunctorUnitIso_naturality {N N' : ModuleCat.{u} A} (g : N ⟶ N') :
    ((tensorBifunctor f).obj (ModuleCat.of A A)).map g ≫ (tensorBifunctorUnitIso f N').hom =
      (tensorBifunctorUnitIso f N).hom ≫ (ModuleCat.extendScalars f).map g := by
  simp only [tensorBifunctorUnitIso, Iso.trans_hom, Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom]
  change ((ModuleCat.extendScalars f).obj (ModuleCat.of A A) ◁
      (ModuleCat.extendScalars f).map g) ≫ _ ≫ _ = _
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (_ ≫ ·) (congrArg (ModuleCat.extendScalars f).map
    (MonoidalCategory.leftUnitor_naturality g))

/-- For fixed `N`, the functor `M ↦ (B ⊗_A M) ⊗_B (B ⊗_A N)` preserves colimits. -/
instance preservesColimitsOfSize_tensorBifunctor_flip_obj (N : ModuleCat.{u} A) :
    PreservesColimitsOfSize.{u, u} ((tensorBifunctor f).flip.obj N) := by
  have : PreservesColimitsOfSize.{u, u} (ModuleCat.extendScalars.{u, u, u} f) :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u}
      (tensorRight ((ModuleCat.extendScalars.{u, u, u} f).obj N) : ModuleCat.{u} B ⥤ _) :=
    preservesColimits_of_natIso
      (BraidedCategory.tensorLeftIsoTensorRight ((ModuleCat.extendScalars.{u, u, u} f).obj N))
  exact preservesColimits_of_natIso (F := ModuleCat.extendScalars.{u, u, u} f ⋙
      tensorRight ((ModuleCat.extendScalars.{u, u, u} f).obj N))
    (G := (tensorBifunctor f).flip.obj N) (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- A natural endomorphism of `(M, N) ↦ (B ⊗_A M) ⊗_B (B ⊗_A N)` is multiplication by an
element of `B`. -/
theorem exists_bifunctor_app_eq_smul (δ : tensorBifunctor f ⟶ tensorBifunctor f) :
    ∃ c : B, ∀ M N, (δ.app M).app N = c • 𝟙 _ := by
  let e := NatIso.ofComponents (tensorBifunctorUnitIso f) (tensorBifunctorUnitIso_naturality f)
  let ζ : ModuleCat.extendScalars.{u, u, u} f ⟶ ModuleCat.extendScalars.{u, u, u} f :=
    e.inv ≫ δ.app (ModuleCat.of A A) ≫ e.hom
  obtain ⟨c, hc⟩ := natTrans_app_eq_smul (P := (⊤ : ObjectProperty (ModuleCat.{u} A)))
    trivial (Functor.whiskerLeft (⊤ : ObjectProperty _).ι ζ)
  have hA : ∀ N, (δ.app (ModuleCat.of A A)).app N = c • 𝟙 _ := fun N => by
    have h := hc ⟨N, trivial⟩
    change (tensorBifunctorUnitIso f N).inv ≫ (δ.app (ModuleCat.of A A)).app N ≫
      (tensorBifunctorUnitIso f N).hom = _ at h
    rwa [Iso.inv_comp_eq, ← Iso.eq_comp_inv, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Iso.hom_inv_id] at h
  refine ⟨c, fun M N => ?_⟩
  let δN : (tensorBifunctor f).flip.obj N ⟶ (tensorBifunctor f).flip.obj N :=
    { app := fun M => (δ.app M).app N
      naturality := fun M M' φ => NatTrans.congr_app (δ.naturality φ) N }
  have h : δN = c • 𝟙 _ := DCAG.EilenbergWatts.natTrans_ext_of_app_unit
    ((hA N).trans (NatTrans.app_smul _ c (𝟙 _)).symm)
  exact (NatTrans.congr_app h M).trans (NatTrans.app_smul M c (𝟙 _))

end ModuleCat.ExtendScalars

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

/-- Pasting four commutative squares. -/
theorem paste_four_squares {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : C}
    (a₀ : x₀ ⟶ y₀) (a₁ : x₁ ⟶ y₁) (a₂ : x₂ ⟶ y₂) (a₃ : x₃ ⟶ y₃) (a₄ : x₄ ⟶ y₄)
    (p₁ : x₀ ⟶ x₁) (p₂ : x₁ ⟶ x₂) (p₃ : x₂ ⟶ x₃) (p₄ : x₃ ⟶ x₄)
    (q₁ : y₀ ⟶ y₁) (q₂ : y₁ ⟶ y₂) (q₃ : y₂ ⟶ y₃) (q₄ : y₃ ⟶ y₄)
    (s₁ : a₀ ≫ q₁ = p₁ ≫ a₁) (s₂ : a₁ ≫ q₂ = p₂ ≫ a₂) (s₃ : a₂ ≫ q₃ = p₃ ≫ a₃)
    (s₄ : a₃ ≫ q₄ = p₄ ≫ a₄) :
    a₀ ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ = (p₁ ≫ p₂ ≫ p₃ ≫ p₄) ≫ a₄ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, s₄]
  simp only [Category.assoc]

/-- A commutative square with invertible horizontal sides gives one with their inverses. -/
theorem square_inv {C : Type*} [Category C] {a b a' b' : C} (e : a ≅ b) (e' : a' ≅ b')
    (x : a ⟶ a') (y : b ⟶ b') (h : x ≫ e'.hom = e.hom ≫ y) : y ≫ e'.inv = e.inv ≫ x := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- Conjugating by isomorphisms preserves a pair of naturality squares. -/
theorem inv_comp_naturality {C : Type*} [Category C] {x y x' y' : C} (a : x ⟶ x') (b : y ⟶ y')
    (E : x ⟶ y) (E' : x' ⟶ y') [IsIso E] [IsIso E'] (T : x ⟶ y) (T' : x' ⟶ y')
    (hE : a ≫ E' = E ≫ b) (hT : a ≫ T' = T ≫ b) : b ≫ inv E' ≫ T' = (inv E ≫ T) ≫ b := by
  rw [Category.assoc, IsIso.eq_inv_comp, ← reassoc_of% hE, IsIso.hom_inv_id_assoc, hT]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section ToposTensor

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- `(M ⊗_A N)^~ ≅ M^~ ⊗ N^~`, in the ringed-topos spelling. -/
def representedAffineToposTensorIso
    (M N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (representedAffineToposAssociated B S hS U).obj (M ⊗ N) ≅
      ((representedAffineToposTensor B S hS U).obj
        ((representedAffineToposAssociated B S hS U).obj M)).obj
        ((representedAffineToposAssociated B S hS U).obj N) :=
  (representedAffineAssociatedTensorIso B S hS U N).app M

/-- `representedAffineToposTensorIso` is natural in the second module. -/
theorem representedAffineToposTensorIso_hom_naturality_right
    (M : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    {N N' : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)} (g : N ⟶ N') :
    (representedAffineToposAssociated B S hS U).map (M ◁ g) ≫
        (representedAffineToposTensorIso B S hS U M N').hom =
      (representedAffineToposTensorIso B S hS U M N).hom ≫
        ((representedAffineToposTensor B S hS U).obj
          ((representedAffineToposAssociated B S hS U).obj M)).map
          ((representedAffineToposAssociated B S hS U).map g) :=
  representedAffineAssociatedTensorIso_hom_naturality_right B S hS U M g

/-- `representedAffineToposTensorIso` is natural in the first module. -/
theorem representedAffineToposTensorIso_hom_naturality_left
    {M M' : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)}
    (f : M ⟶ M') (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    (representedAffineToposAssociated B S hS U).map (f ▷ N) ≫
        (representedAffineToposTensorIso B S hS U M' N).hom =
      (representedAffineToposTensorIso B S hS U M N).hom ≫
        ((representedAffineToposTensor B S hS U).map
          ((representedAffineToposAssociated B S hS U).map f)).app
          ((representedAffineToposAssociated B S hS U).obj N) :=
  (representedAffineAssociatedTensorIso B S hS U N).hom.naturality f

end ToposTensor

end AlgebraicGeometry.Space

end
