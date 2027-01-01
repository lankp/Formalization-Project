/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Localization.IndexCategory
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.DerivedCategories.Localization.Resolutions
public import Preliminaries.DerivedCategories.MapBifunctorNatIso
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor

/-!
# The derived category is the localization of the K-flat complexes

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories.  The K-flat complexes form
a triangulated subcategory of `K(B)`.  If every complex has a K-flat resolution, `D(B)` is its
localization at the quasi-isomorphisms, and `Tot(F(-, -))` descends to a derived bifunctor
`D(A) ⥤ D(B) ⥤ D(D)`.

## Main definitions

* `CochainComplex.KFlatBifunctor.kFlatObjects`, `kFlatObjectsLeft`: the K-flat objects of `K(B)` and
  the left K-flat ones of `K(A)`.
* `CochainComplex.KFlatBifunctor.kFlatQ`, `kFlatQLeft`: the functors from these to the derived
  categories.
* `CochainComplex.KFlatBifunctor.homotopyBifunctor`: `F` on the homotopy categories.
* `CochainComplex.KFlatBifunctor.derivedBifunctor`: `F` on the derived categories.
* `CochainComplex.KFlatBifunctor.comparison`: its value at K-flat complexes.

## Main results

* `CochainComplex.KFlatBifunctor.kFlatObjects_isTriangulated`: the K-flat objects are a triangulated
  subcategory.
* `CochainComplex.KFlatBifunctor.kFlatQ_isLocalization`, `kFlatQLeft_isLocalization`: the derived
  categories are localizations of the K-flat objects.
* `CochainComplex.KFlatBifunctor.kFlatToDerived_inverts`: `Tot(F(-, -))` inverts quasi-isomorphisms
  between K-flat objects.

## References

* [Stacks Project, Tag 0G6E](https://stacks.math.columbia.edu/tag/0G6E)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The objects `K` of `K(B)` whose image under `Φ_G = Tot(F(G, -))` is acyclic. -/
abbrev acyclicPreimage (G : CochainComplex A ℤ) :
    ObjectProperty (HomotopyCategory B (ComplexShape.up ℤ)) :=
  (HomotopyCategory.subcategoryAcyclic D).inverseImage
    (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhi F G)

/-- The K-flat objects of the homotopy category `K(B)`. -/
abbrev kFlatObjects : ObjectProperty (HomotopyCategory B (ComplexShape.up ℤ)) :=
  fun K ↦ KFlat F K.as

/-- K-flatness of an object of `K(B)` is membership in every `acyclicPreimage` at an acyclic
complex, which is what exhibits it as an intersection of triangulated object properties. -/
theorem kFlatObjects_iff (K : HomotopyCategory B (ComplexShape.up ℤ)) :
    kFlatObjects F K ↔
      ∀ G : CochainComplex A ℤ, G.Acyclic → acyclicPreimage F G K := by
  constructor
  · intro hK G hG
    exact (mem_subcategoryAcyclic_bifunctorPhi_iff F G K.as).2 (hK G hG)
  · intro hK G hG
    exact (mem_subcategoryAcyclic_bifunctorPhi_iff F G K.as).1 (hK G hG)

/-- An object property which is the intersection of a family of triangulated object properties
is triangulated. -/
private theorem isTriangulated_of_forall_isTriangulated {C ι : Type*} [Category C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) (S : ι → Prop) (Q : ι → ObjectProperty C)
    [∀ i, (Q i).IsClosedUnderIsomorphisms] (hQ : ∀ i, S i → (Q i).IsTriangulated)
    (hP : ∀ K, P K ↔ ∀ i, S i → Q i K) :
    P.IsTriangulated := by
  refine { exists_zero := ?_, isStableUnderShiftBy := ?_, ext₂' := ?_ }
  · obtain ⟨Z, hZ⟩ := ‹HasZeroObject C›
    refine ⟨Z, hZ, (hP _).2 fun i hi ↦ ?_⟩
    have := hQ i hi
    exact (Q i).prop_of_isZero hZ
  · refine fun n ↦ ⟨fun K hK ↦ (hP _).2 fun i hi ↦ ?_⟩
    have := hQ i hi
    exact (Q i).le_shift n K ((hP K).1 hK i hi)
  · intro T hT h₁ h₃
    refine P.le_isoClosure _ ((hP _).2 fun i hi ↦ ?_)
    have := hQ i hi
    exact (Q i).ext_of_isTriangulatedClosed₂ T hT ((hP _).1 h₁ i hi) ((hP _).1 h₃ i hi)

/-- The K-flat objects span a triangulated subcategory of `K(B)`: each `acyclicPreimage` is
the preimage of the acyclic objects along the triangulated functor `Φ_G`, and K-flatness is
their intersection. -/
theorem kFlatObjects_isTriangulated : (kFlatObjects F).IsTriangulated :=
  isTriangulated_of_forall_isTriangulated _ (fun G : CochainComplex A ℤ ↦ G.Acyclic)
    (acyclicPreimage F) (fun G _ ↦ by
      let := DCAG.SheafOfModules.Tensor.Reduction.bifunctorXi F G
      have := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhi_isTriangulated F G
      infer_instance) (kFlatObjects_iff F)

/-! ### K-flatness in the left variable -/

/-- A cochain complex `K` of objects of `A` is left K-flat for `F` when the total complex
`Tot(F(K, G))` is acyclic for every acyclic cochain complex `G` of objects of `B`. -/
def KFlatLeft (K : CochainComplex A ℤ) : Prop :=
  ∀ G : CochainComplex B ℤ, G.Acyclic → (totalComplex F K G).Acyclic

/-- `Tot(F(K, -))` for a left K-flat `K` takes a morphism with acyclic mapping cone to a
morphism with acyclic mapping cone. The cone of the image is the image of the cone, by
`DCAG.SheafOfModules.Tensor.Reduction.bifunctorMappingConeIso` — the left-factor-fixed companion
  of the
`bifunctorMappingConeIsoR` which `acyclic_mappingCone_of_kFlat` uses. -/
theorem acyclic_mappingCone_of_kFlatLeft (K : CochainComplex A ℤ) (hK : KFlatLeft F K)
    {X Y : CochainComplex B ℤ} (f : X ⟶ Y)
    (hf : (CochainComplex.mappingCone f).Acyclic) :
    (CochainComplex.mappingCone
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj K).map f)).Acyclic := by
  intro n
  exact HomologicalComplex.ExactAt.of_iso (hK (CochainComplex.mappingCone f) hf n)
    (DCAG.SheafOfModules.Tensor.Reduction.bifunctorMappingConeIso F K f)

/-- The total complex with a left K-flat first factor preserves quasi-isomorphisms in the second
factor. -/
theorem quasiIso_of_kFlatLeft (K : CochainComplex A ℤ) (hK : KFlatLeft F K)
    {X Y : CochainComplex B ℤ} (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj K).map f) :=
  (quasiIso_iff_acyclic_mappingCone _).2
    (acyclic_mappingCone_of_kFlatLeft F K hK f ((quasiIso_iff_acyclic_mappingCone f).1 hf))

section Flip

/-- Transposing the arguments of `F` exchanges left and right K-flatness: the two total
complexes are the two total complexes of transposed double complexes, and Mathlib's
`HomologicalComplex.mapBifunctorFlipIso` identifies them, Koszul signs included. -/
theorem kFlatLeft_iff_kFlat_flip (K : CochainComplex A ℤ) :
    KFlatLeft F K ↔ KFlat F.flip K :=
  ⟨fun hK G hG n ↦ (hK G hG n).of_iso
      (HomologicalComplex.mapBifunctorFlipIso K G F (ComplexShape.up ℤ)).symm,
    fun hK G hG n ↦ (hK G hG n).of_iso
      (HomologicalComplex.mapBifunctorFlipIso K G F (ComplexShape.up ℤ))⟩

end Flip

/-- The image in `K(D)` of `Tot(F(K, G))` is acyclic if and only if the value at `K` of the functor
`bifunctorPhiR` of `G` is. -/
theorem mem_subcategoryAcyclic_bifunctorPhiR_iff
    (G : CochainComplex B ℤ) (K : CochainComplex A ℤ) :
    HomotopyCategory.subcategoryAcyclic D
        ((DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR F G).obj
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ↔
      (totalComplex F K G).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact (HomotopyCategory.subcategoryAcyclic D).prop_iff_of_iso
    ((DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiRFactors F G).app K)

/-- The objects `K` of `K(A)` whose image under `Φ^R_G = Tot(F(-, G))` is acyclic. -/
abbrev acyclicPreimageLeft (G : CochainComplex B ℤ) :
    ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  (HomotopyCategory.subcategoryAcyclic D).inverseImage
    (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR F G)

/-- The left K-flat objects of the homotopy category `K(A)`. -/
abbrev kFlatObjectsLeft : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  fun K ↦ KFlatLeft F K.as

/-- Left K-flatness of an object of `K(A)` is membership in every `acyclicPreimageLeft` at
an acyclic complex. -/
theorem kFlatObjectsLeft_iff (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    kFlatObjectsLeft F K ↔
      ∀ G : CochainComplex B ℤ, G.Acyclic → acyclicPreimageLeft F G K :=
  ⟨fun hK G hG ↦ (mem_subcategoryAcyclic_bifunctorPhiR_iff F G K.as).2 (hK G hG),
    fun hK G hG ↦ (mem_subcategoryAcyclic_bifunctorPhiR_iff F G K.as).1 (hK G hG)⟩

/-- The left K-flat objects form a triangulated subcategory of `K(A)`. -/
theorem kFlatObjectsLeft_isTriangulated : (kFlatObjectsLeft F).IsTriangulated :=
  isTriangulated_of_forall_isTriangulated _ (fun G : CochainComplex B ℤ ↦ G.Acyclic)
    (acyclicPreimageLeft F) (fun G _ ↦ by
      let := DCAG.SheafOfModules.Tensor.Reduction.bifunctorXiR F G
      have := DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR_isTriangulated F G
      infer_instance) (kFlatObjectsLeft_iff F)

/-! ### The K-flat subcategory localizes to the derived category -/

/-- The quasi-isomorphisms of `K(C)` are saturated and compatible with the triangulation, being
the homological kernel of the homology functor. -/
theorem quasiIso_isSaturated_and_isCompatibleWithTriangulation (C : Type*) [Category C]
    [Abelian C] :
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).IsSaturated ∧
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).IsCompatibleWithTriangulation := by
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  refine CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation H _
    fun X Y f ↦ ?_
  let _ : H.ShiftSequence ℤ := CategoryTheory.Functor.ShiftSequence.tautological H ℤ
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact H.mem_homologicalKernel_trW_iff f

/-- The quasi-isomorphisms between K-flat objects of `K(B)`. -/
abbrev kFlatQuasiIso : MorphismProperty (kFlatObjects F).FullSubcategory :=
  (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).inverseImage (kFlatObjects F).ι

/-- The inclusion of the K-flat objects of `K(B)`, as a morphism of localizers. -/
def kFlatLocalizer :
    CategoryTheory.LocalizerMorphism (kFlatQuasiIso F)
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) where
  functor := (kFlatObjects F).ι
  map _ _ _ hf := hf

/-- If every complex has a K-flat resolution, so does every object of `K(B)`. -/
theorem kFlatLocalizer_hasLeftResolutions
    (hres : ∀ G : CochainComplex B ℤ, ∃ (P : CochainComplex B ℤ) (f : P ⟶ G),
      KFlat F P ∧ QuasiIso f) :
    (kFlatLocalizer F).HasLeftResolutions := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨P, f, hP, hf⟩ := hres K
  exact ⟨{
    X₁ := ⟨(HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj P, hP⟩
    w := (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map f
    hw := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf }⟩

/-- The K-flat objects localize to the whole derived category. The inclusion of the
K-flat subcategory of `K(B)` is a localized equivalence for the quasi-isomorphisms: the
quasi-isomorphisms are saturated and compatible with the triangulation because they are the
homological kernel of the homology functor, the K-flat objects are a triangulated
subcategory, and every object has a K-flat resolution. -/
instance kFlatLocalizer_isLocalizedEquivalence_of_hasLeftResolutions
    [(kFlatLocalizer F).HasLeftResolutions] :
    (kFlatLocalizer F).IsLocalizedEquivalence := by
  let P := kFlatObjects F
  let _ : P.IsTriangulated := kFlatObjects_isTriangulated F
  obtain ⟨hS, _⟩ := quasiIso_isSaturated_and_isCompatibleWithTriangulation B
  exact (P.isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence
    _ hS).2.2 ‹_›

/-- The quasi-isomorphisms between left K-flat objects of `K(A)`. -/
abbrev kFlatQuasiIsoLeft : MorphismProperty (kFlatObjectsLeft F).FullSubcategory :=
  (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage (kFlatObjectsLeft F).ι

/-- The inclusion of the left K-flat objects of `K(A)`, as a morphism of localizers. -/
def kFlatLocalizerLeft :
    CategoryTheory.LocalizerMorphism (kFlatQuasiIsoLeft F)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) where
  functor := (kFlatObjectsLeft F).ι
  map _ _ _ hf := hf

/-- A supply of left K-flat resolutions resolves every object of `K(A)`. -/
theorem kFlatLocalizerLeft_hasLeftResolutions
    (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      KFlatLeft F P ∧ QuasiIso f) :
    (kFlatLocalizerLeft F).HasLeftResolutions := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨P, f, hP, hf⟩ := hres K
  exact ⟨{
    X₁ := ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P, hP⟩
    w := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f
    hw := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf }⟩

/-- The left K-flat objects localize to the derived category `D(A)` if there are enough of them. -/
instance kFlatLocalizerLeft_isLocalizedEquivalence_of_hasLeftResolutions
    [(kFlatLocalizerLeft F).HasLeftResolutions] :
    (kFlatLocalizerLeft F).IsLocalizedEquivalence := by
  let P := kFlatObjectsLeft F
  let _ : P.IsTriangulated := kFlatObjectsLeft_isTriangulated F
  obtain ⟨hS, _⟩ := quasiIso_isSaturated_and_isCompatibleWithTriangulation A
  exact (P.isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence
    _ hS).2.2 ‹_›

/-! ### The descent of `F` to the homotopy categories -/

section HomotopyDescent

/-- `Tot(F(-, -))` as a bifunctor on cochain complexes, landing in `K(D)`. -/
abbrev totalToHomotopy :
    CochainComplex A ℤ ⥤ CochainComplex B ℤ ⥤ HomotopyCategory D (ComplexShape.up ℤ) :=
  F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomotopyCategory.quotient D (ComplexShape.up ℤ))

/-- A functor of complexes which factors through `K(C)` sends homotopy equivalences to
isomorphisms, since the factorization sends the isomorphism in `K(C)` to an isomorphism. -/
private theorem isIso_map_of_homotopyEquivalences {C E : Type*} [Category C] [Category E]
    [Abelian C] (Φ : HomotopyCategory C (ComplexShape.up ℤ) ⥤ E)
    (T : CochainComplex C ℤ ⥤ E) (e : HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ Φ ≅ T)
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (hf : HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ) f) : IsIso (T.map f) := by
  have : IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) :=
    CategoryTheory.Localization.inverts (HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ)) f hf
  exact (NatIso.isIso_map_iff e f).1 (Φ.map_isIso _)

/-- A homotopy equivalence in the first variable becomes an isomorphism in `K(D)`. The functor
`Φ^R_{K₂} : K(A) ⥤ K(D)` induced by `Tot(F(-, K₂))` sends the image of a homotopy equivalence, which
is already an isomorphism of `K(A)`, to an isomorphism; `bifunctorPhiRFactors` transports that back
to the total complexes. -/
theorem isIso_quotient_map_map_app
    {K₁ L₁ : CochainComplex A ℤ} (f : K₁ ⟶ L₁)
    (hf : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f)
    (K₂ : CochainComplex B ℤ) :
    IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).map f).app K₂)) :=
  isIso_map_of_homotopyEquivalences _ ((totalToHomotopy F).flip.obj K₂)
    (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiRFactors F K₂) f hf

/-- A homotopy equivalence in the second variable becomes an isomorphism in `K(D)`, by
the same argument through `bifunctorPhiFactors`. -/
theorem isIso_quotient_map_obj_map
    (L₁ : CochainComplex A ℤ)
    {K₂ L₂ : CochainComplex B ℤ} (g : K₂ ⟶ L₂)
    (hg : HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ) g) :
    IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj L₁).map g)) :=
  isIso_map_of_homotopyEquivalences _ ((totalToHomotopy F).obj L₁)
    (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiFactors F L₁) g hg

/-- `Tot(F(-, -))` inverts homotopy equivalences in both variables, which is the
`IsInvertedBy₂` condition that `Localization.lift₂` requires. -/
theorem totalToHomotopy_inverts :
    MorphismProperty.IsInvertedBy₂
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
      (totalToHomotopy F) := by
  rintro ⟨K₁, K₂⟩ ⟨L₁, L₂⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have h₁ := isIso_quotient_map_map_app F f hf K₂
  have h₂ := isIso_quotient_map_obj_map F L₁ g hg
  change IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).map f).app K₂) ≫
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj L₁).map g))
  infer_instance

/-- The descent of `F` to a bifunctor on the homotopy categories, `K(A) ⥤ K(B) ⥤ K(D)`. The total
complex `Tot(F(K, L))` is homotopy invariant in each variable, and `HomotopyCategory.quotient` is a
localization at the homotopy equivalences. See also [SGA, 4½ Etat_0 1.3.3]. -/
@[stacks 0G6E "the functor on homotopy categories"]
noncomputable def homotopyBifunctor :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ HomotopyCategory B (ComplexShape.up ℤ) ⥤
      HomotopyCategory D (ComplexShape.up ℤ) :=
  CategoryTheory.Localization.lift₂ (totalToHomotopy F) (totalToHomotopy_inverts F)
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))

/-- The descent agrees with `Tot(F(-, -))` on complexes, as a `Lifting₂` datum. -/
noncomputable instance homotopyBifunctor_lifting :
    CategoryTheory.Localization.Lifting₂
      (HomotopyCategory.quotient A (ComplexShape.up ℤ))
      (HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
      (totalToHomotopy F) (homotopyBifunctor F) :=
  inferInstanceAs (CategoryTheory.Localization.Lifting₂ _ _ _ _ _
    (CategoryTheory.Localization.lift₂ (totalToHomotopy F) (totalToHomotopy_inverts F) _ _))

end HomotopyDescent

/-- The quasi-isomorphisms between the objects of a triangulated subcategory of `K(C)` admit a
left calculus of fractions: they are the `trW` of the acyclic objects pulled back along the
inclusion. -/
private theorem hasLeftCalculusOfFractions_quasiIso_inverseImage_ι (C : Type*) [Category C]
    [Abelian C] (P : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)))
    [P.IsTriangulated] :
    ((HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).inverseImage
      P.ι).HasLeftCalculusOfFractions := by
  have h : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).inverseImage P.ι =
      ((HomotopyCategory.subcategoryAcyclic C).inverseImage P.ι).trW := by
    ext X Y f
    change HomotopyCategory.quasiIso _ _ (P.ι.map f) ↔ _
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact ((HomotopyCategory.subcategoryAcyclic C).inverseImage_trW_iff P.ι f).symm
  rw [h]
  infer_instance

/-- The quasi-isomorphisms between K-flat objects admit a left calculus of fractions: they
are the `trW` of the acyclic objects pulled back along the inclusion, and `kFlatObjects` is
triangulated. This is one of the preliminaries the exactness of the descended bifunctor
rests on. -/
theorem kFlatQuasiIso_hasLeftCalculusOfFractions :
    (kFlatQuasiIso F).HasLeftCalculusOfFractions :=
  have := kFlatObjects_isTriangulated F
  hasLeftCalculusOfFractions_quasiIso_inverseImage_ι B _

/-- The mirror, on the left K-flat objects of `K(A)`. -/
theorem kFlatQuasiIsoLeft_hasLeftCalculusOfFractions :
    (kFlatQuasiIsoLeft F).HasLeftCalculusOfFractions :=
  have := kFlatObjectsLeft_isTriangulated F
  hasLeftCalculusOfFractions_quasiIso_inverseImage_ι A _

section Derived

variable [HasDerivedCategory B]

/-- The K-flat objects of `K(B)`, viewed in the derived category `D(B)`. -/
abbrev kFlatQ : (kFlatObjects F).FullSubcategory ⥤ DerivedCategory B :=
  (kFlatObjects F).ι ⋙ DerivedCategory.Qh

/-- `D(B)` is the localization of the K-flat objects of `K(B)` at the quasi-isomorphisms. -/
instance kFlatQ_isLocalization_of_hasLeftResolutions [(kFlatLocalizer F).HasLeftResolutions] :
    (kFlatQ F).IsLocalization (kFlatQuasiIso F) :=
  LocalizerMorphism.IsLocalizedEquivalence.isLocalization
    (kFlatLocalizer F) (DerivedCategory.Qh (C := B))

/-- `kFlatQ_isLocalization_of_hasLeftResolutions`, with the existence of K-flat resolutions as
the explicit hypothesis `hres` instead of an instance. -/
theorem kFlatQ_isLocalization
    (hres : ∀ G : CochainComplex B ℤ, ∃ (P : CochainComplex B ℤ) (f : P ⟶ G),
      KFlat F P ∧ QuasiIso f) :
    (kFlatQ F).IsLocalization (kFlatQuasiIso F) :=
  have := kFlatLocalizer_hasLeftResolutions F hres
  inferInstance

end Derived

section DerivedLeft

variable [HasDerivedCategory A]

/-- The left K-flat objects of `K(A)`, viewed in the derived category `D(A)`. -/
abbrev kFlatQLeft : (kFlatObjectsLeft F).FullSubcategory ⥤ DerivedCategory A :=
  (kFlatObjectsLeft F).ι ⋙ DerivedCategory.Qh

/-- `D(A)` is the localization of the left K-flat objects of `K(A)` at the
quasi-isomorphisms. With `kFlatQ_isLocalization_of_hasLeftResolutions` this supplies both
localizations that `Localization.lift₂` needs in order to descend `F` to a bifunctor
`D(A) ⥤ D(B) ⥤ D(D)`. -/
instance kFlatQLeft_isLocalization_of_hasLeftResolutions
    [(kFlatLocalizerLeft F).HasLeftResolutions] :
    (kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F) :=
  LocalizerMorphism.IsLocalizedEquivalence.isLocalization
    (kFlatLocalizerLeft F) (DerivedCategory.Qh (C := A))

/-- `kFlatQLeft_isLocalization_of_hasLeftResolutions`, with the existence of left K-flat
resolutions as the explicit hypothesis `hres` instead of an instance. -/
theorem kFlatQLeft_isLocalization
    (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      KFlatLeft F P ∧ QuasiIso f) :
    (kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F) :=
  have := kFlatLocalizerLeft_hasLeftResolutions F hres
  inferInstance

end DerivedLeft

/-! ### The descent to the derived categories -/

section DerivedDescent

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]

/-- If `Φ` lifts `T` along a localization `L`, then `G ∘ Φ` inverts `L f` once `G ∘ T` inverts
`f`. -/
private theorem isIso_map_map_of_lifting {C H E E' : Type*} [Category C] [Category H]
    [Category E] [Category E'] (L : C ⥤ H) (W : MorphismProperty C) (T : C ⥤ E) (Φ : H ⥤ E)
    [CategoryTheory.Localization.Lifting L W T Φ] (G : E ⥤ E') {X Y : C} (f : X ⟶ Y)
    (h : IsIso (G.map (T.map f))) : IsIso (G.map (Φ.map (L.map f))) :=
  (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (CategoryTheory.Localization.Lifting.iso L W T Φ) G) f).2 h

omit [HasDerivedCategory A] [HasDerivedCategory B] in
/-- A quasi-isomorphism of `K(A)` becomes an isomorphism of `D(D)` after `Tot(F(-, K₂))`,
for K-flat `K₂`. The `Lifting₂.snd` datum of `homotopyBifunctor` turns this into the
corresponding statement about total complexes, which is `quasiIso_of_kFlat`. -/
theorem isIso_Qh_map_homotopyBifunctor_map_app
    {X Y : HomotopyCategory A (ComplexShape.up ℤ)} (φ : X ⟶ Y)
    (hφ : HomotopyCategory.quasiIso A (ComplexShape.up ℤ) φ)
    (Z : HomotopyCategory B (ComplexShape.up ℤ)) (hZ : kFlatObjects F Z) :
    IsIso ((DerivedCategory.Qh (C := D)).map
      (((homotopyBifunctor F).map φ).app Z)) := by
  obtain ⟨K₁, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨L₁, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  obtain ⟨K₂, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective φ
  have hiso : IsIso ((DerivedCategory.Qh (C := D)).map
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).map f).app K₂))) := by
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact quasiIso_of_kFlat F K₂ hZ f ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).1 hφ)
  have := CategoryTheory.Localization.Lifting₂.snd
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (totalToHomotopy F) (homotopyBifunctor F) K₂
  exact isIso_map_map_of_lifting (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    ((totalToHomotopy F).flip.obj K₂)
    ((homotopyBifunctor F).flip.obj ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj K₂))
    _ f hiso

omit [HasDerivedCategory A] [HasDerivedCategory B] in
/-- The mirror: a quasi-isomorphism of `K(B)` becomes an isomorphism of `D(D)` after
`Tot(F(K₁, -))` for left K-flat `K₁`, by `quasiIso_of_kFlatLeft`. -/
theorem isIso_Qh_map_homotopyBifunctor_obj_map
    (W : HomotopyCategory A (ComplexShape.up ℤ)) (hW : kFlatObjectsLeft F W)
    {X Y : HomotopyCategory B (ComplexShape.up ℤ)} (ψ : X ⟶ Y)
    (hψ : HomotopyCategory.quasiIso B (ComplexShape.up ℤ) ψ) :
    IsIso ((DerivedCategory.Qh (C := D)).map
      (((homotopyBifunctor F).obj W).map ψ)) := by
  obtain ⟨K₁, rfl⟩ := HomotopyCategory.quotient_obj_surjective W
  obtain ⟨K₂, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨L₂, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map_surjective ψ
  have hiso : IsIso ((DerivedCategory.Qh (C := D)).map
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj K₁).map g))) := by
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact quasiIso_of_kFlatLeft F K₁ hW g ((HomotopyCategory.quotient_map_mem_quasiIso_iff g).1 hψ)
  have := CategoryTheory.Localization.Lifting₂.fst
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (totalToHomotopy F) (homotopyBifunctor F) K₁
  exact isIso_map_map_of_lifting (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    ((totalToHomotopy F).obj K₁)
    ((homotopyBifunctor F).obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K₁))
    _ g hiso

/-- `Tot(F(-, -))` on the (left) K-flat objects of the homotopy categories, landing in
`D(D)`: the bifunctor whose descent along the two localizations is the derived bifunctor. -/
noncomputable abbrev kFlatToDerived :
    (kFlatObjectsLeft F).FullSubcategory ⥤ (kFlatObjects F).FullSubcategory ⥤
      DerivedCategory D :=
  ((((Functor.whiskeringLeft₂ (DerivedCategory D)).obj (kFlatObjectsLeft F).ι).obj
      (kFlatObjects F).ι).obj
    (homotopyBifunctor F ⋙ (Functor.whiskeringRight _ _ _).obj
      (DerivedCategory.Qh (C := D))))

omit [HasDerivedCategory A] [HasDerivedCategory B] in
/-- `Tot(F(-, -))` inverts quasi-isomorphisms between (left) K-flat objects, which is the
`IsInvertedBy₂` condition `Localization.lift₂` needs in order to descend the bifunctor from
the K-flat objects of the homotopy categories to the derived categories. -/
theorem kFlatToDerived_inverts :
    MorphismProperty.IsInvertedBy₂ (kFlatQuasiIsoLeft F) (kFlatQuasiIso F)
      (kFlatToDerived F) := by
  rintro ⟨K, L⟩ ⟨K', L'⟩ ⟨f, g⟩ ⟨hf, hg⟩
  have h₁ : IsIso ((DerivedCategory.Qh (C := D)).map
      (((homotopyBifunctor F).map f.hom).app L.1)) :=
    isIso_Qh_map_homotopyBifunctor_map_app F f.hom hf L.1 L.2
  have h₂ : IsIso ((DerivedCategory.Qh (C := D)).map
      (((homotopyBifunctor F).obj K'.1).map g.hom)) :=
    isIso_Qh_map_homotopyBifunctor_obj_map F K'.1 K'.2 g.hom hg
  change IsIso ((DerivedCategory.Qh (C := D)).map
        (((homotopyBifunctor F).map f.hom).app L.1) ≫
      (DerivedCategory.Qh (C := D)).map
        (((homotopyBifunctor F).obj K'.1).map g.hom))
  infer_instance

/-- The derived bifunctor `D(A) ⥤ D(B) ⥤ D(D)` induced by `F`, obtained by descending
`Tot(F(-, -))` along the two K-flat localizations. -/
noncomputable def derivedBifunctor
    [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
    [(kFlatQ F).IsLocalization (kFlatQuasiIso F)] :
    DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory D :=
  CategoryTheory.Localization.lift₂ (kFlatToDerived F) (kFlatToDerived_inverts F)
    (kFlatQLeft F) (kFlatQ F)

section Comparison

variable [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

/-- `derivedBifunctor` is induced by `kFlatToDerived`, as a `Lifting₂` datum. -/
noncomputable instance derivedBifunctor_lifting :
    CategoryTheory.Localization.Lifting₂ (kFlatQLeft F) (kFlatQ F)
      (kFlatQuasiIsoLeft F) (kFlatQuasiIso F)
      (kFlatToDerived F) (derivedBifunctor F) := by
  unfold derivedBifunctor
  infer_instance

/-- The natural isomorphism exhibiting `derivedBifunctor` as the descent of
`kFlatToDerived`. -/
noncomputable def derivedBifunctorComparisonIso :=
  CategoryTheory.Localization.Lifting₂.iso (kFlatQLeft F) (kFlatQ F)
    (kFlatQuasiIsoLeft F) (kFlatQuasiIso F) (kFlatToDerived F) (derivedBifunctor F)

/-- The derived bifunctor at a left K-flat and a K-flat complex is their total complex ([stacks
06YU]). -/
noncomputable def comparison (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (hK : KFlatLeft F K) (hL : KFlat F L) :
    ((derivedBifunctor F).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (totalComplex F K L) :=
  ((derivedBifunctor F).mapIso
      ((DerivedCategory.quotientCompQhIso A).app K).symm).app
      (DerivedCategory.Q.obj L) ≪≫
    ((derivedBifunctor F).obj ((DerivedCategory.Qh (C := A)).obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))).mapIso
      ((DerivedCategory.quotientCompQhIso B).app L).symm ≪≫
    ((derivedBifunctorComparisonIso F).app
        ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩).app
      ⟨(HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj L, hL⟩ ≪≫
    (DerivedCategory.Qh (C := D)).mapIso
      (((CategoryTheory.Localization.Lifting₂.iso
          (HomotopyCategory.quotient A (ComplexShape.up ℤ))
          (HomotopyCategory.quotient B (ComplexShape.up ℤ))
          (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
          (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
          (totalToHomotopy F) (homotopyBifunctor F)).app K).app L) ≪≫
    (DerivedCategory.quotientCompQhIso D).app (totalComplex F K L)

end Comparison
section Exactness

variable [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

attribute [local instance] kFlatObjects_isTriangulated kFlatObjectsLeft_isTriangulated

/-- The functor `Φ^R_{K₂} : K(A) ⥤ K(D)` is a lift of `Tot(F(-, K₂))` along the passage to the
homotopy category, by `bifunctorPhiRFactors`. -/
noncomputable instance liftingBifunctorPhiR (K₂ : CochainComplex B ℤ) :
    CategoryTheory.Localization.Lifting
      (HomotopyCategory.quotient A (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
      ((totalToHomotopy F).flip.obj K₂)
      (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR F K₂) :=
  ⟨DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiRFactors F K₂⟩

/-- The mirror lift, for the second variable: `Φ_{K₁}` lifts `Tot(F(K₁, -))`. -/
noncomputable instance liftingBifunctorPhi (K₁ : CochainComplex A ℤ) :
    CategoryTheory.Localization.Lifting
      (HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
      ((totalToHomotopy F).obj K₁)
      (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhi F K₁) :=
  ⟨DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiFactors F K₁⟩

attribute [local instance] kFlatQuasiIso_hasLeftCalculusOfFractions
  kFlatQuasiIsoLeft_hasLeftCalculusOfFractions

omit [HasDerivedCategory A] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)] in
/-- The K-flat objects are essentially surjective onto the derived category. -/
theorem kFlatQ_essSurj : (kFlatQ F).EssSurj :=
  CategoryTheory.Localization.essSurj (kFlatQ F) (kFlatQuasiIso F)

omit [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)] in
/-- The mirror, on the left. -/
theorem kFlatQLeft_essSurj : (kFlatQLeft F).EssSurj :=
  CategoryTheory.Localization.essSurj (kFlatQLeft F) (kFlatQuasiIsoLeft F)

attribute [local instance] kFlatQ_essSurj kFlatQLeft_essSurj

omit [HasDerivedCategory A] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)] in
/-- Arrows of the derived category are essentially surjective images of arrows between
K-flat objects; needed to descend triangulatedness along the localization. -/
theorem kFlatQ_mapArrow_essSurj : (kFlatQ F).mapArrow.EssSurj :=
  CategoryTheory.Localization.essSurj_mapArrow (kFlatQ F) (kFlatQuasiIso F)

omit [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)] in
/-- The mirror, on the left. -/
theorem kFlatQLeft_mapArrow_essSurj : (kFlatQLeft F).mapArrow.EssSurj :=
  CategoryTheory.Localization.essSurj_mapArrow (kFlatQLeft F) (kFlatQuasiIsoLeft F)

end Exactness

end DerivedDescent

/-! ### Naturality of the K-flat comparison -/

section Naturality

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

/-- The left K-flat cochain complexes, as an object property of `CochainComplex A ℤ`. -/
abbrev kFlatComplexesLeft : ObjectProperty (CochainComplex A ℤ) := fun K ↦ KFlatLeft F K

/-- The K-flat cochain complexes, as an object property of `CochainComplex B ℤ`. -/
abbrev kFlatComplexes : ObjectProperty (CochainComplex B ℤ) := fun K ↦ KFlat F K

/-- The homotopy quotient, from left K-flat complexes to left K-flat objects. -/
noncomputable abbrev kFlatQuotientLeft :
    (kFlatComplexesLeft F).FullSubcategory ⥤ (kFlatObjectsLeft F).FullSubcategory :=
  (kFlatObjectsLeft F).lift
    ((kFlatComplexesLeft F).ι ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (fun K ↦ K.2)

/-- The homotopy quotient, from K-flat complexes to K-flat objects. -/
noncomputable abbrev kFlatQuotient :
    (kFlatComplexes F).FullSubcategory ⥤ (kFlatObjects F).FullSubcategory :=
  (kFlatObjects F).lift
    ((kFlatComplexes F).ι ⋙ HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (fun K ↦ K.2)

/-- Left K-flat complexes viewed in `D(A)`. -/
noncomputable abbrev kFlatComplexQLeft :=
  (kFlatComplexesLeft F).ι ⋙ (DerivedCategory.Q (C := A))

/-- K-flat complexes viewed in `D(B)`. -/
noncomputable abbrev kFlatComplexQ :=
  (kFlatComplexes F).ι ⋙ (DerivedCategory.Q (C := B))

/-- Taking the homotopy quotient and then into `D(A)` is going into `D(A)` directly. -/
noncomputable def kFlatQuotientCompQIsoLeft :
    kFlatQuotientLeft F ⋙ kFlatQLeft F ≅ kFlatComplexQLeft F :=
  Functor.isoWhiskerLeft (kFlatComplexesLeft F).ι (DerivedCategory.quotientCompQhIso A)

/-- The mirror, in `D(B)`. -/
noncomputable def kFlatQuotientCompQIso :
    kFlatQuotient F ⋙ kFlatQ F ≅ kFlatComplexQ F :=
  Functor.isoWhiskerLeft (kFlatComplexes F).ι (DerivedCategory.quotientCompQhIso B)

omit [HasDerivedCategory A] [HasDerivedCategory B]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)] in
/-- In the derived category, the map of total complexes induced by `f` followed by that induced by
`g` is the map induced by both. -/
theorem Q_map_mapBifunctorMap_merge
    {K K' : CochainComplex A ℤ} {L L' : CochainComplex B ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap f (𝟙 L) F
          (ComplexShape.up ℤ)) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap (𝟙 K') g F
          (ComplexShape.up ℤ)) =
      DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap f g F
        (ComplexShape.up ℤ)) := by
  rw [← Functor.map_comp, HomologicalComplex.mapBifunctorMap_comp, Category.comp_id,
    Category.id_comp]

end Naturality

end CochainComplex.KFlatBifunctor

end
