/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineBidualityBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineBidualitySlice
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.ModelBiduality
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CommutativeAlgebra.Ext.DerivedFiniteness
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleProjectiveDetection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedEvaluation
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Criteria

/-!
# Biduality for a bounded complex with coherent cohomology on an affine scheme

Let `R` be a Noetherian ring, `ω` a dualizing complex for `R` and `L` a bounded object of `D(R)`
with finite cohomology. On `X = Spec R` the biduality morphism `L̃ ⟶ R𝓗om(R𝓗om(L̃, ω̃), ω̃)` of
[Stacks, Tag 0A89] is an isomorphism. Both sides are associated to objects of `D(R)`
([Stacks, Tag 06Z0], [Stacks, Tag 0A6H]), so it suffices that composition with the biduality
morphism is bijective on the morphisms from the shifts of `𝒪_X`. This holds because the duality
functor of `D(R)` is bijective on morphisms.

## Main results

* `DCAG.SheafOfModules.bijective_comp_derivedBiduality_iff`: on a ringed space, postcomposition
  with the biduality morphism is bijective exactly when the duality functor on morphisms is.
* `DCAG.Duality.isIso_derivedBiduality_derivedTilde_of_bounded`: the biduality morphism of
  `ω̃`, `L̃` on `Spec R` is an isomorphism.

## References

* [Stacks, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
* [Stacks, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

namespace DCAG.SheafOfModules

section RingedSpace

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- Evaluation is dinatural in the internal-hom variable. For `g : Z ⟶ L`, the morphism
`R𝓗om(L, K) ⟶ R𝓗om(Z, K)` induced by `g`, tensored with `Z` and followed by evaluation, is
`R𝓗om(L, K) ⊗ g` followed by evaluation. -/
theorem derivedSheafHomCounit_dinatural (K : DerivedCategory (StructureSheafModules Rc))
    {Z L : DerivedCategory (StructureSheafModules Rc)} (g : Z ⟶ L) :
    ((derivedTensor Rc).map (((derivedSheafHom Rc).map g.op).app K)).app Z ≫
        derivedSheafHomCounit Rc Z K =
      ((derivedTensor Rc).obj (((derivedSheafHom Rc).obj (op L)).obj K)).map g ≫
        derivedSheafHomCounit Rc L K := by
  rw [derivedTensor_map_app_comp_derivedSheafHomCounit Rc (((derivedSheafHom Rc).obj (op L)).obj K)
      Z K (((derivedSheafHom Rc).map g.op).app K),
    derivedSheafHomCounit_whiskerLeft_eq Rc K g]

/-- The biduality morphism is natural in its argument: for `g : L ⟶ L'`,
`g ≫ β_{L'} = β_L ≫ R𝓗om(R𝓗om(g, K), K)`. -/
theorem derivedBiduality_naturality (K : DerivedCategory (StructureSheafModules Rc))
    {L L' : DerivedCategory (StructureSheafModules Rc)} (g : L ⟶ L') :
    g ≫ derivedBiduality Rc K L' = derivedBiduality Rc K L ≫
      ((derivedSheafHom Rc).map (((derivedSheafHom Rc).map g.op).app K).op).app K :=
  CategoryTheory.BidualityTransfer.comp_biduality_eq (derivedTensor Rc)
    (derivedTensorBraiding Rc) (fun f B ↦ derivedTensorBraiding_naturality_left Rc f B)
    (fun A _ _ f ↦ derivedTensorBraiding_naturality_right Rc A f) g
    (derivedSheafHomCounit Rc L K) (derivedSheafHomCounit Rc L' K)
    (derivedSheafHomCounit Rc _ K) (derivedSheafHomCounit Rc _ K)
    (fun W ↦ (tensorHomBijective_derivedSheafHomCounit' Rc _ K W).1)
    (derivedBiduality Rc K L) (derivedBiduality_spec Rc K L)
    (derivedBiduality Rc K L') (derivedBiduality_spec Rc K L')
    _ (derivedSheafHomCounit_dinatural Rc K g) _ (derivedSheafHomCounit_dinatural Rc K _)

/-- Postcomposition with the biduality morphism is the duality functor on morphisms, up to a
bijection: `g ↦ g ≫ β_L` on `Hom(Z, L)` is bijective exactly when `g ↦ R𝓗om(g, K)`,
`Hom(Z, L) ⟶ Hom(R𝓗om(L, K), R𝓗om(Z, K))`, is. -/
theorem bijective_comp_derivedBiduality_iff (K L Z : DerivedCategory (StructureSheafModules Rc)) :
    Function.Bijective (fun g : Z ⟶ L ↦ g ≫ derivedBiduality Rc K L) ↔
      Function.Bijective (fun g : Z ⟶ L ↦ ((derivedSheafHom Rc).map g.op).app K) :=
  CategoryTheory.BidualityTransfer.bijective_comp_iff_bijective (derivedTensor Rc)
    (derivedTensorBraiding Rc) (fun f B ↦ derivedTensorBraiding_naturality_left Rc f B)
    (derivedSheafHomCounit Rc L K) (derivedSheafHomCounit Rc Z K)
    (fun W ↦ tensorHomBijective_derivedSheafHomCounit' Rc Z K W)
    (derivedSheafHomCounit Rc _ K)
    (fun W ↦ tensorHomBijective_derivedSheafHomCounit' Rc _ K W)
    (derivedBiduality Rc K L) (derivedBiduality_spec Rc K L)
    (fun g ↦ ((derivedSheafHom Rc).map g.op).app K)
    (fun g ↦ derivedSheafHomCounit_dinatural Rc K g)

end RingedSpace

end DCAG.SheafOfModules

namespace DCAG.Duality

open DCAG.SheafOfModules

variable (R : CommRingCat.{u})

/-- A nonzero module receives a nonzero morphism from the ring. -/
theorem exists_hom_ring_ne_zero (F : ModuleCat.{u} R) (hF : ¬ IsZero F) :
    ∃ ψ : ModuleCat.of R R ⟶ F, ψ ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : F, x ≠ 0 := by
    by_contra hs
    push Not at hs
    exact hF (@ModuleCat.isZero_of_subsingleton _ _ F ⟨fun a b ↦ by rw [hs a, hs b]⟩)
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R F x), fun h ↦ hx ?_⟩
  simpa using congrArg (fun φ ↦ φ.hom (1 : R)) h

/-- An object of `D^{≤ n}(R)`, for `R` Noetherian, with finite cohomology modules is
pseudo-coherent. -/
theorem isPseudoCoherent_of_isLE_of_finite_homology [IsNoetherianRing R]
    (Y : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (hY : Y.IsLE n) (hYf : ∀ i : ℤ,
      Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj Y)) :
    DCAG.PseudoCoherence.IsPseudoCoherent Y :=
  ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    Y 0 (R : Type u)).2.1).2 ⟨⟨n, fun i hi ↦ DerivedCategory.isZero_of_isLE Y n i hi⟩, hYf⟩

/-- The ring, placed in one degree, is pseudo-coherent. -/
theorem isPseudoCoherent_singleFunctor_ring [IsNoetherianRing R] (j : ℤ) :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)) := by
  refine isPseudoCoherent_of_isLE_of_finite_homology R _ j inferInstance fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    have : Module.Finite R ((𝟭 (ModuleCat.{u} R)).obj (ModuleCat.of R R)) :=
      inferInstanceAs (Module.Finite R R)
    exact Module.Finite.equiv
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) k).app
        (ModuleCat.of R R)).symm.toLinearEquiv
  · have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) k).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R))) := by
      rcases lt_or_gt_of_ne hk with h | h
      · exact DerivedCategory.isZero_of_isGE _ j k h
      · exact DerivedCategory.isZero_of_isLE _ j k h
    exact Module.Finite.of_surjective (0 : R →ₗ[R] _) fun y ↦
      ⟨0, (ModuleCat.subsingleton_of_isZero hz).elim _ _⟩

/-- For `W`, `L` pseudo-coherent and `ω` bounded below, if `g ↦ RHom_R(g, ω)` is bijective on
`Hom(W, L)`, then `g ↦ R𝓗om(g, ω̃)` is bijective on `Hom(W̃, L̃)`. -/
theorem bijective_derivedSheafHom_map_derivedTilde
    [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (ω L W : DerivedCategory (ModuleCat.{u} R))
    (hL : DCAG.PseudoCoherence.IsPseudoCoherent L)
    (hW : DCAG.PseudoCoherence.IsPseudoCoherent W)
    (hω : (DerivedCategory.TStructure.t).plus ω)
    (hbij : Function.Bijective (fun g : W ⟶ L ↦
      (DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))).hom.map
        (show (op L, ω) ⟶ (op W, ω) from (g.op, 𝟙 ω)))) :
    Function.Bijective (fun g : (tilde.functor R).mapDerivedCategory.obj W ⟶
        (tilde.functor R).mapDerivedCategory.obj L ↦
      ((derivedSheafHom (Spec R).sheaf).map g.op).app
        ((tilde.functor R).mapDerivedCategory.obj ω)) := by
  let hff := tildeMapDerivedCategoryFullyFaithful R
  let θL := affinePseudoCoherentDerivedSheafHomIso R L ω hL hω
  let θW := affinePseudoCoherentDerivedSheafHomIso R W ω hW hω
  rw [← Function.Bijective.of_comp_iff _ (hff.map_bijective W L)]
  have hfun : ((fun g : (tilde.functor R).mapDerivedCategory.obj W ⟶
        (tilde.functor R).mapDerivedCategory.obj L ↦
      ((derivedSheafHom (Spec R).sheaf).map g.op).app
        ((tilde.functor R).mapDerivedCategory.obj ω)) ∘
        fun g : W ⟶ L ↦ (tilde.functor R).mapDerivedCategory.map g) =
      (fun y ↦ (θL.hom ≫ y) ≫ θW.inv) ∘ (fun h ↦ (tilde.functor R).mapDerivedCategory.map h) ∘
        (fun g : W ⟶ L ↦
          (DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))).hom.map
            (show (op L, ω) ⟶ (op W, ω) from (g.op, 𝟙 ω))) :=
    funext fun g ↦
      (Iso.eq_comp_inv _).2 (affinePseudoCoherentDerivedSheafHomIso_natural_left R hL hW hω g)
  rw [hfun]
  refine Function.Bijective.comp ?_ ((hff.map_bijective _ _).comp hbij)
  exact θW.symm.homToEquiv.bijective.comp θL.symm.homFromEquiv.bijective

/-- A morphism between complexes of sheaves associated to objects of `D(R)` is an isomorphism if the
postcomposition with it is bijective on the morphisms from every shift of the structure sheaf. -/
private theorem isIso_of_bijective_comp_derivedTilde_single
    {L M : DerivedCategory (ModuleCat.{u} R)}
    (f : (tilde.functor R).mapDerivedCategory.obj L ⟶ (tilde.functor R).mapDerivedCategory.obj M)
    (hf : ∀ j : ℤ, Function.Bijective
      (fun g : (tilde.functor R).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)) ⟶ _ ↦ g ≫ f)) :
    IsIso f := by
  let F := tildeMapDerivedCategoryFullyFaithful R
  suffices IsIso (F.preimage f) from
    F.map_preimage f ▸ Functor.map_isIso (tilde.functor R).mapDerivedCategory (F.preimage f)
  refine DerivedCategory.isIso_of_bijective_comp_singleFunctor_projective (ModuleCat.of R R)
    (exists_hom_ring_ne_zero R) _ fun j ↦ ?_
  rw [← Function.Bijective.of_comp_iff' (F.map_bijective _ M)]
  convert (hf j).comp (F.map_bijective _ L) using 1
  funext a
  exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (F.map_preimage f))

/-- For a bounded object `L` of `D(R)` with finite cohomology, the double dual of `L̃` with respect
to `ω̃` is the complex of sheaves associated to some object of `D(R)`. -/
private theorem nonempty_doubleDual_derivedTilde_iso
    [IsNoetherianRing R] [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (ω L : DerivedCategory (ModuleCat.{u} R)) (hω : Dualizing.IsDualizingComplex ω)
    (m m' : ℤ) (hLge : L.IsGE m) (hLle : L.IsLE m')
    (hL : ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj L)) :
    ∃ M : DerivedCategory (ModuleCat.{u} R), Nonempty
      (((derivedSheafHom (Spec R).sheaf).obj (op (((derivedSheafHom (Spec R).sheaf).obj
        (op ((tilde.functor R).mapDerivedCategory.obj L))).obj
          ((tilde.functor R).mapDerivedCategory.obj ω)))).obj
            ((tilde.functor R).mapDerivedCategory.obj ω) ≅
        (tilde.functor R).mapDerivedCategory.obj M) := by
  let d₀ := DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))
  obtain ⟨a, b, hamp⟩ := hω.finiteInjectiveDimension
  have hωge := DCAG.InjectiveDimension.isGE_of_hasInjectiveAmplitude ω a b hamp
  let P := d₀.hom.obj (op L, ω)
  have hP : DCAG.PseudoCoherence.IsPseudoCoherent P :=
    isPseudoCoherent_of_isLE_of_finite_homology R P (b - m)
      (DCAG.DerivedHom.derivedHom_isLE_of_isGE_of_injectiveAmplitude d₀ L ω m a b hLge hamp)
      fun i ↦ DCAG.DerivedHom.finite_homology_derivedHom d₀ L ω m' a hLle hωge hL
        hω.finiteCohomology i
  let θ := affinePseudoCoherentDerivedSheafHomIso R L ω
    (isPseudoCoherent_of_isLE_of_finite_homology R L m' hLle hL) ⟨a, hωge⟩
  exact ⟨d₀.hom.obj (op P, ω), ⟨((derivedSheafHom (Spec R).sheaf).mapIso θ.op).symm.app _ ≪≫
    affinePseudoCoherentDerivedSheafHomIso R P ω hP ⟨a, hωge⟩⟩⟩

variable [IsNoetherianRing R]
  [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} (Spec R).sheaf)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (Tensor.sheafTensor (Spec R).sheaf) (ComplexShape.up ℤ)]

/-- Biduality for a bounded complex with finite cohomology on an affine scheme. For `R`
Noetherian, `ω` a dualizing complex for `R` and `L` a bounded object of `D(R)` with finite
cohomology, the biduality morphism `L̃ ⟶ R𝓗om(R𝓗om(L̃, ω̃), ω̃)` on `Spec R` is an isomorphism. -/
theorem isIso_derivedBiduality_derivedTilde_of_bounded
    (ω L : DerivedCategory (ModuleCat.{u} R)) (hω : Dualizing.IsDualizingComplex ω)
    (m m' : ℤ) (hLge : L.IsGE m) (hLle : L.IsLE m')
    (hL : ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj L)) :
    IsIso (derivedBiduality (Spec R).sheaf ((tilde.functor R).mapDerivedCategory.obj ω)
      ((tilde.functor R).mapDerivedCategory.obj L)) := by
  obtain ⟨M, ⟨E⟩⟩ := nonempty_doubleDual_derivedTilde_iso R ω L hω m m' hLge hLle hL
  obtain ⟨a, b, hamp⟩ := hω.finiteInjectiveDimension
  let β := derivedBiduality (Spec R).sheaf ((tilde.functor R).mapDerivedCategory.obj ω)
    ((tilde.functor R).mapDerivedCategory.obj L)
  have : IsIso E.hom := E.isIso_hom
  suffices IsIso (β ≫ E.hom) from IsIso.of_isIso_comp_right β E.hom
  refine isIso_of_bijective_comp_derivedTilde_single R _ fun j ↦ ?_
  have hβ := (bijective_comp_derivedBiduality_iff (Spec R).sheaf _ _ _).2
    (bijective_derivedSheafHom_map_derivedTilde R ω L _
      (isPseudoCoherent_of_isLE_of_finite_homology R L m' hLle hL)
      (isPseudoCoherent_singleFunctor_ring R j)
      ⟨a, DCAG.InjectiveDimension.isGE_of_hasInjectiveAmplitude ω a b hamp⟩
      (Dualizing.bijective_derivedHom_map_of_finiteCohomology ω L _ hω hL))
  exact (funext fun g ↦ Category.assoc g β E.hom :
    (fun y ↦ y ≫ E.hom) ∘ (· ≫ β) = (· ≫ β ≫ E.hom)) ▸ E.homToEquiv.bijective.comp hβ

end DCAG.Duality
