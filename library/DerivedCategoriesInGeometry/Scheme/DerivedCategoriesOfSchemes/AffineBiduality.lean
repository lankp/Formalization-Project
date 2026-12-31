/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineBiduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHomBoundedAbove
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Duality.DerivedTilde.AffineBidualityBounded
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryBounds
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleMorphismHomology
public import Preliminaries.DerivedCategories.Functor
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Biduality for a complex with coherent cohomology on an affine Noetherian scheme

Let `R` be a Noetherian ring, `ω` a dualizing complex for `R` and `L` an object of `D(R)` with
finite cohomology modules. On `X = Spec R` the biduality morphism of [Stacks, Tag 0A89]

`L̃ ⟶ R𝓗om(R𝓗om(L̃, ω̃), ω̃)`

is an isomorphism. In each degree both sides are unchanged when `L` is replaced by a truncation, and
for bounded `L` the statement is known.

## Main results

* `DCAG.Duality.isIso_derivedBiduality_derivedTilde`: the biduality morphism of `ω̃`, `L̃` on
  `Spec R` is an isomorphism.

## References

* [Stacks, Tag 0A89](https://stacks.math.columbia.edu/tag/0A89)
* [Stacks, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks, Tag 08I0](https://stacks.math.columbia.edu/tag/08I0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace
  AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

namespace DCAG.Duality

open DCAG.SheafOfModules

variable (R : CommRingCat.{u})

/-- In a commutative square with two opposite sides invertible, one of the other sides is invertible
if and only if the last one is. -/
private lemma isIso_iff_of_comp_eq {V : Type*} [Category* V] {X Y X' Y' : V} {f : X ⟶ Y}
    {g : X ⟶ X'} {h : X' ⟶ Y'} {k : Y ⟶ Y'} (hsq : f ≫ k = g ≫ h) [IsIso g] [IsIso k] :
    IsIso f ↔ IsIso h := by
  rw [← isIso_comp_right_iff f k, hsq, isIso_comp_left_iff]

section Main

variable [IsNoetherianRing R]
  [HasSheafify (Opens.grothendieckTopology (Spec R)) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology (Spec R)).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `ω` have injective amplitude in `[a, b]`. If `E` lies in `D^{≥ k}(R)`, then the double dual
of `E^~` lies in `D^{≥ a - (b - k)}`. -/
private theorem isGE_doubleDual_derivedTilde (ω E : DerivedCategory (ModuleCat.{u} R))
    (k a b : ℤ) (hω : DCAG.InjectiveDimension.HasInjectiveAmplitude ω a b) (hE : E.IsGE k) :
    (((derivedSheafHom (Spec R).sheaf).flip.obj ((tilde.functor R).mapDerivedCategory.obj ω)).obj
      (op (((derivedSheafHom (Spec R).sheaf).flip.obj
        ((tilde.functor R).mapDerivedCategory.obj ω)).obj
          (op ((tilde.functor R).mapDerivedCategory.obj E))))).IsGE (a - (b - k)) :=
  have := DCAG.InjectiveDimension.isGE_of_hasInjectiveAmplitude ω a b hω
  have hK : ((tilde.functor R).mapDerivedCategory.obj ω).IsGE a :=
    CategoryTheory.Functor.isGE_mapDerivedCategory_obj _ ω a this
  isGE_derivedSheafHom (Spec R).sheaf _ _ (b - k) a
    (isLE_derivedSheafHom_derivedTilde_of_injectiveAmplitude R E ω k a b hE hω) hK

/-- Let `ω` have injective amplitude in `[a, b]`. If `E` lies in `D^{≤ k}(R)` and has finite
cohomology modules, then the double dual of `E^~` lies in `D^{≤ b - (a - k)}`. -/
private theorem isLE_doubleDual_derivedTilde (ω E : DerivedCategory (ModuleCat.{u} R))
    (k a b : ℤ) (hω : DCAG.InjectiveDimension.HasInjectiveAmplitude ω a b) (hE : E.IsLE k)
    (hEf : ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj E)) :
    (((derivedSheafHom (Spec R).sheaf).flip.obj ((tilde.functor R).mapDerivedCategory.obj ω)).obj
      (op (((derivedSheafHom (Spec R).sheaf).flip.obj
        ((tilde.functor R).mapDerivedCategory.obj ω)).obj
          (op ((tilde.functor R).mapDerivedCategory.obj E))))).IsLE (b - (a - k)) := by
  let D := (derivedSheafHom (Spec R).sheaf).flip.obj ((tilde.functor R).mapDerivedCategory.obj ω)
  let θ := affinePseudoCoherentDerivedSheafHomIso R E ω
    (isPseudoCoherent_of_isLE_of_finite_homology R E k hE hEf)
    ⟨a, DCAG.InjectiveDimension.isGE_of_hasInjectiveAmplitude ω a b hω⟩
  have h : (D.obj (op ((tilde.functor R).mapDerivedCategory.obj
      ((DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))).hom.obj (op E, ω))))).IsLE
        (b - (a - k)) := isLE_derivedSheafHom_derivedTilde_of_injectiveAmplitude R _ ω (a - k) a b
    (DCAG.DerivedHom.derivedHom_isGE_of_isLE_of_injectiveAmplitude
      (DCAG.DerivedHom.derivedHomAdjunction (R := (R : Type u))) E ω k a b hE hω) hω
  exact DerivedCategory.TStructure.t.isLE_of_iso (D.mapIso θ.op) _

variable [(Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} (Spec R).sheaf).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} (Spec R).sheaf)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (Tensor.sheafTensor (Spec R).sheaf) (ComplexShape.up ℤ)]

omit [IsNoetherianRing R] in
/-- Let `T₁ ⟶ T₂ ⟶ T₃` be a distinguished triangle in `D(𝒪_X)` and `D = R𝓗om(-, K)`. If the
cohomology of `T₃` and of `D(D(T₃))` vanishes in the degrees `i - 1` and `i`, then the biduality
morphism of `T₁` is an isomorphism in the degree `i` if and only if that of `T₂` is. -/
private theorem isIso_homology_derivedBiduality_iff_of_isZero_obj₃
    (K : DerivedCategory (StructureSheafModules (Spec R).sheaf))
    (T : Triangle (DerivedCategory (StructureSheafModules (Spec R).sheaf))) (hT : T ∈ distTriang _)
    (i m m' : ℤ) (hm : i < m) (hm' : i < m') (h : T.obj₃.IsGE m)
    (h' : (((derivedSheafHom (Spec R).sheaf).flip.obj K).obj
      (op (((derivedSheafHom (Spec R).sheaf).flip.obj K).obj (op T.obj₃)))).IsGE m') :
    IsIso ((DerivedCategory.homologyFunctor _ i).map
        (derivedBiduality (Spec R).sheaf K T.obj₁)) ↔
      IsIso ((DerivedCategory.homologyFunctor _ i).map
        (derivedBiduality (Spec R).sheaf K T.obj₂)) := by
  let D := (derivedSheafHom (Spec R).sheaf).flip.obj K
  let H := DerivedCategory.homologyFunctor (StructureSheafModules (Spec R).sheaf) i
  obtain ⟨_, hD⟩ := exists_distinguished_derivedSheafHom_first (Spec R).sheaf K _
    (exists_distinguished_derivedSheafHom_first (Spec R).sheaf K _ hT).choose_spec
  have h₁ : IsIso (H.map T.mor₁) := DerivedCategory.isIso_homologyMap_mor₁ _ hT i
    (DerivedCategory.isZero_of_isGE _ m i hm) (DerivedCategory.isZero_of_isGE _ m (i - 1) (by lia))
  have h₂ : IsIso (H.map (D.map (D.map T.mor₁.op).op)) :=
    DerivedCategory.isIso_homologyMap_mor₁ _ hD i
    (DerivedCategory.isZero_of_isGE _ m' i hm' (hX := h'))
    (DerivedCategory.isZero_of_isGE _ m' (i - 1) (by lia) (hX := h'))
  have hn := congrArg H.map (derivedBiduality_naturality (Spec R).sheaf K T.mor₁)
  exact @isIso_iff_of_comp_eq
    _ _ _ _ _ _ _ _ _ _ ((H.map_comp _ _).symm.trans (hn.trans (H.map_comp _ _))).symm h₁ h₂

omit [IsNoetherianRing R] in
/-- Let `T₁ ⟶ T₂ ⟶ T₃` be a distinguished triangle in `D(𝒪_X)` and `D = R𝓗om(-, K)`. If the
cohomology of `T₁` and of `D(D(T₁))` vanishes in the degrees `i` and `i + 1`, then the biduality
morphism of `T₂` is an isomorphism in the degree `i` if and only if that of `T₃` is. -/
private theorem isIso_homology_derivedBiduality_iff_of_isZero_obj₁
    (K : DerivedCategory (StructureSheafModules (Spec R).sheaf))
    (T : Triangle (DerivedCategory (StructureSheafModules (Spec R).sheaf))) (hT : T ∈ distTriang _)
    (i m m' : ℤ) (hm : m < i) (hm' : m' < i) (h : T.obj₁.IsLE m)
    (h' : (((derivedSheafHom (Spec R).sheaf).flip.obj K).obj
      (op (((derivedSheafHom (Spec R).sheaf).flip.obj K).obj (op T.obj₁)))).IsLE m') :
    IsIso ((DerivedCategory.homologyFunctor _ i).map
        (derivedBiduality (Spec R).sheaf K T.obj₂)) ↔
      IsIso ((DerivedCategory.homologyFunctor _ i).map
        (derivedBiduality (Spec R).sheaf K T.obj₃)) := by
  let D := (derivedSheafHom (Spec R).sheaf).flip.obj K
  let H := DerivedCategory.homologyFunctor (StructureSheafModules (Spec R).sheaf) i
  obtain ⟨_, hD⟩ := exists_distinguished_derivedSheafHom_first (Spec R).sheaf K _
    (exists_distinguished_derivedSheafHom_first (Spec R).sheaf K _ hT).choose_spec
  have h₁ : IsIso (H.map T.mor₂) := DerivedCategory.isIso_homologyMap_mor₂ _ hT i
    (DerivedCategory.isZero_of_isLE _ m i hm) (DerivedCategory.isZero_of_isLE _ m (i + 1) (by lia))
  have h₂ : IsIso (H.map (D.map (D.map T.mor₂.op).op)) :=
    DerivedCategory.isIso_homologyMap_mor₂ _ hD i
    (DerivedCategory.isZero_of_isLE _ m' i hm' (hX := h'))
    (DerivedCategory.isZero_of_isLE _ m' (i + 1) (by lia) (hX := h'))
  have hn := congrArg H.map (derivedBiduality_naturality (Spec R).sheaf K T.mor₂)
  exact @isIso_iff_of_comp_eq
    _ _ _ _ _ _ _ _ _ _ ((H.map_comp _ _).symm.trans (hn.trans (H.map_comp _ _))).symm h₁ h₂

/-- Biduality for a complex with finite cohomology on an affine scheme. For `R` Noetherian,
`ω` a dualizing complex for `R` and `L` an object of `D(R)` all of whose cohomology modules are
finite, the biduality morphism `L̃ ⟶ R𝓗om(R𝓗om(L̃, ω̃), ω̃)` on `Spec R` is an isomorphism. -/
theorem isIso_derivedBiduality_derivedTilde
    (ω L : DerivedCategory (ModuleCat.{u} R)) (hω : Dualizing.IsDualizingComplex ω)
    (hL : ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj L)) :
    IsIso (derivedBiduality (Spec R).sheaf ((tilde.functor R).mapDerivedCategory.obj ω)
      ((tilde.functor R).mapDerivedCategory.obj L)) := by
  let t : Triangulated.TStructure (DerivedCategory (ModuleCat.{u} R)) :=
    DerivedCategory.TStructure.t
  let F := (tilde.functor R).mapDerivedCategory
  obtain ⟨a, b, hab⟩ := hω.finiteInjectiveDimension
  refine (DerivedCategory.isIso_iff (C := StructureSheafModules (Spec R).sheaf) _).2 fun i ↦ ?_
  let n := max i (i + (b - a))
  let p := min i (i - (b - a))
  let L₁ := (t.truncLE n).obj L
  have hL₁ := DCAG.DerivedHomFiniteness.finite_homology_truncLE L hL n
  have h₃ : ((t.truncGE (n + 1)).obj L).IsGE (n + 1) := inferInstanceAs (t.IsGE _ (n + 1))
  have h₁ : ((t.truncLE (p - 1)).obj L₁).IsLE (p - 1) := inferInstanceAs (t.IsLE _ (p - 1))
  have hF₃ : (F.obj ((t.truncGE (n + 1)).obj L)).IsGE (n + 1) :=
    CategoryTheory.Functor.isGE_mapDerivedCategory_obj _ _ _ h₃
  have hF₁ : (F.obj ((t.truncLE (p - 1)).obj L₁)).IsLE (p - 1) :=
    DCAG.Homology.isLE_mapDerivedCategory_obj _ _ _
  refine (isIso_homology_derivedBiduality_iff_of_isZero_obj₃ R (F.obj ω) _
    (F.map_distinguished _ (t.triangleLEGE_distinguished n (n + 1) rfl L)) i (n + 1)
    (a - (b - (n + 1))) (by lia) (by lia) hF₃
    (isGE_doubleDual_derivedTilde R ω _ _ a b hab h₃)).1 ?_
  refine (isIso_homology_derivedBiduality_iff_of_isZero_obj₁ R (F.obj ω) _
    (F.map_distinguished _ (t.triangleLEGE_distinguished (p - 1) p (by lia) L₁)) i (p - 1)
    (b - (a - (p - 1))) (by lia) (by lia) hF₁
    (isLE_doubleDual_derivedTilde R ω _ _ a b hab h₁
      (DCAG.DerivedHomFiniteness.finite_homology_truncLE L₁ hL₁ (p - 1)))).2 ?_
  have h := isIso_derivedBiduality_derivedTilde_of_bounded R ω ((t.truncGE p).obj L₁) hω p n
    (inferInstanceAs (t.IsGE _ p)) (inferInstanceAs (t.IsLE ((t.truncGE p).obj L₁) n))
    (DCAG.DerivedHomFiniteness.finite_homology_truncGE L₁ hL₁ p)
  exact Functor.map_isIso (DerivedCategory.homologyFunctor
    (StructureSheafModules (Spec R).sheaf) i) (derivedBiduality (Spec R).sheaf (F.obj ω)
      (F.obj ((t.truncGE p).obj L₁)))

end Main

end DCAG.Duality
