/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedChangeOfRings.lean
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Shift.Opposite
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse

/-!
# Left derived functors computed by K-flat complexes

`R` is a commutative ring, and `U` is a functor on the complexes of `R`-modules that factors through
the homotopy category.  Every complex has a K-flat resolution, so K-flat complexes compute the left
derived functor of `U` if `U` inverts the quasi-isomorphisms between them.

## Main results

* `CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat`: a comparison
  `Q ⋙ F ⟶ U` that is invertible on K-flat complexes makes `F` the left derived functor of `U`.
* `CochainComplex.DerivedTensor.KFlatDerived.isIso_app_of_kFlat`: the converse, if `U` inverts the
  quasi-isomorphisms between K-flat complexes.
* `CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_postcomp_of_isIso_on_kFlat`: such
  a left derived functor remains one after composition with any functor.
* `CochainComplex.DerivedTensor.KFlatDerived.isTriangulated_of_isIso_on_kFlat`: it is exact if `U`
  is exact on the homotopy category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.LeftDerivedByResolutions
open CochainComplex.Tor (moduleTensorBifunctor)

namespace CochainComplex.DerivedExtensionScalars

/-- Let `E` be a functor such that composition with it is fully faithful.  If `G` is the right Kan
extension of `F` along `L`, then it is that of `E ⋙ F` along `E ⋙ L`. -/
lemma isRightKanExtension_precomp_of_fullyFaithful
    {C C' D H : Type*} [Category* C] [Category* C'] [Category* D] [Category* H]
    (E : C' ⥤ C) [((whiskeringLeft C' C H).obj E).Full]
    [((whiskeringLeft C' C H).obj E).Faithful]
    (L : C ⥤ D) (F : C ⥤ H) (G : D ⥤ H) (α : L ⋙ G ⟶ F)
    [G.IsRightKanExtension α] :
    G.IsRightKanExtension ((Functor.associator E L G).hom ≫ whiskerLeft E α) := by
  have : (RightExtension.precomp L F E).IsEquivalence := by
    dsimp only [RightExtension.precomp]
    infer_instance
  let h := (Limits.IsTerminal.isTerminalIffObj (RightExtension.precomp L F E)
    (RightExtension.mk G α)).1 (G.isUniversalOfIsRightKanExtension α)
  exact ⟨⟨Limits.IsTerminal.ofIso h (CostructuredArrow.isoMk (Iso.refl G))⟩⟩

end CochainComplex.DerivedExtensionScalars

namespace CochainComplex.DerivedTensor

section

universe u v

/-- Every object of the homotopy category has a quasi-isomorphism from a K-flat complex. -/
lemma exists_kFlat_resolution_homotopy {R : Type u} [CommRing R]
    (X : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) :
    ∃ (Y : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) (_ : CochainComplex.KFlat Y.as)
      (s : Y ⟶ X), HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ) s :=
  have ⟨K, s, hK, _, hs, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution X.as
  ⟨(HomotopyCategory.quotient _ _).obj K, hK, (HomotopyCategory.quotient _ _).map s,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩

end

namespace KFlatDerived

universe v u w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
  {H : Type*} [Category* H]
  (U : CochainComplex (ModuleCat.{max u v} R) ℤ ⥤ H)
  (Uh : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ) ⥤ H)
  (e : HomotopyCategory.quotient _ _ ⋙ Uh ≅ U)
  (F : DerivedCategory (ModuleCat.{max u v} R) ⥤ H)

variable {Uh F} in
/-- A comparison on the homotopy category that is invertible on K-flat complexes makes `F` the left
derived functor. -/
private lemma isLeftDerivedFunctor_homotopy (α : DerivedCategory.Qh ⋙ F ⟶ Uh)
    (hα : ∀ X, CochainComplex.KFlat X.as → IsIso (α.app X)) :
    F.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) := by
  refine isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ))
    (fun X ↦ CochainComplex.KFlat X.as) exists_kFlat_resolution_homotopy
    Uh (fun {X Y} s hs hX hY ↦ ?_) DerivedCategory.Qh F α hα
  have := hα X hX
  have := hα Y hY
  have : IsIso (DerivedCategory.Qh.map s) := (DerivedCategory.isIso_Qh_map_iff s).2 hs
  rw [← isIso_comp_left_iff (α.app X), ← α.naturality s]
  dsimp only [Functor.comp_map]
  infer_instance

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} R)] in
/-- A transformation between functors on the homotopy category that is given on complexes comes from
one on the homotopy category. -/
private lemma exists_whiskerLeft_quotient_eq
    {G G' : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ) ⥤ H}
    (α₀ : HomotopyCategory.quotient _ _ ⋙ G ⟶ HomotopyCategory.quotient _ _ ⋙ G') :
    ∃ α : G ⟶ G', whiskerLeft (HomotopyCategory.quotient _ _) α = α₀ := by
  let T := (whiskeringLeft _ _ H).obj (HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ))
  have : T.Full := inferInstanceAs
    (((whiskeringLeft _ _ H).obj (CategoryTheory.Quotient.functor (homotopic _ _))).Full)
  exact ⟨T.preimage α₀, T.map_preimage α₀⟩

include Uh e in
/-- Let `U` be a functor on complexes that factors through the homotopy category.  If a comparison
`Q ⋙ F ⟶ U` is invertible on K-flat complexes, then `F` is the left derived functor of `U`. -/
theorem isLeftDerivedFunctor_of_isIso_on_kFlat (β : DerivedCategory.Q ⋙ F ⟶ U)
    (hβ : ∀ K : CochainComplex (ModuleCat.{max u v} R) ℤ, K.KFlat → IsIso (β.app K)) :
    F.IsLeftDerivedFunctor β (HomologicalComplex.quasiIso _ (.up ℤ)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ)
  let q := DerivedCategory.quotientCompQhIso (ModuleCat.{max u v} R)
  let α₀ : Q ⋙ (DerivedCategory.Qh ⋙ F) ⟶ Q ⋙ Uh := whiskerRight q.hom F ≫ β ≫ e.inv
  obtain ⟨α, hα₀⟩ := exists_whiskerLeft_quotient_eq α₀
  have := isLeftDerivedFunctor_homotopy α fun X hX ↦ by
    rw [show α.app X = α₀.app X.as from NatTrans.congr_app hα₀ X.as]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso (F.map (q.hom.app X.as))))
      (IsIso.comp_isIso' (hβ X.as hX) (inferInstanceAs (IsIso (e.inv.app X.as))))
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension F α
    (HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ))
  have hk := DerivedExtensionScalars.isRightKanExtension_precomp_of_fullyFaithful
    Q DerivedCategory.Qh Uh F α
  have hke : F.IsRightKanExtension (whiskerRight q.hom F ≫ β) := by
    apply (Functor.isRightKanExtension_iff_of_iso₂
      ((Functor.associator Q DerivedCategory.Qh F).hom ≫ whiskerLeft Q α)
      (whiskerRight q.hom F ≫ β) e (Iso.refl F) ?_).mp hk
    rw [hα₀]
    ext X
    simp [α₀]
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  apply (Functor.isRightKanExtension_iff_postcomp₁ (𝟭 _)
    ((Q ⋙ DerivedCategory.Qh).rightUnitor ≪≫ q) β).2
  apply Functor.isRightKanExtension_of_iso F.leftUnitor.symm (whiskerRight q.hom F ≫ β)
  ext X
  simp only [comp_obj, Iso.symm_hom, Iso.trans_hom, whiskerRight_comp, Category.assoc,
    NatTrans.comp_app, id_obj, whiskerLeft_app, leftUnitor_inv_app, associator_inv_app,
    whiskerRight_app, rightUnitor_hom_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.id_comp _

variable {Uh} in
/-- If `Uh` inverts the quasi-isomorphisms between K-flat complexes, then it has a left derived
functor, and the comparison is invertible on K-flat complexes. -/
lemma exists_isLeftDerivedFunctor_homotopy
    (hUh : ∀ {X Y} (s : X ⟶ Y), HomotopyCategory.quasiIso _ (.up ℤ) s →
      CochainComplex.KFlat X.as → CochainComplex.KFlat Y.as → IsIso (Uh.map s)) :
    ∃ (G : DerivedCategory (ModuleCat.{max u v} R) ⥤ H) (α : DerivedCategory.Qh ⋙ G ⟶ Uh),
      G.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso _ (.up ℤ)) ∧
        ∀ X, CochainComplex.KFlat X.as → IsIso (α.app X) := by
  let W := HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ)
  let P : ObjectProperty (HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) :=
    fun X ↦ CochainComplex.KFlat X.as
  have := hasPointwiseLeftDerivedFunctor_of_resolutions W P exists_kFlat_resolution_homotopy Uh hUh
  exact ⟨Uh.totalLeftDerived DerivedCategory.Qh W,
    Uh.totalLeftDerivedCounit DerivedCategory.Qh W, inferInstance,
    isIso_app_of_resolutions W P exists_kFlat_resolution_homotopy Uh hUh DerivedCategory.Qh _ _⟩

variable {U Uh F} in
/-- The comparison on complexes of a comparison on the homotopy category. -/
def comparisonOfHomotopy (α : DerivedCategory.Qh ⋙ F ⟶ Uh) : DerivedCategory.Q ⋙ F ⟶ U :=
  whiskerRight (DerivedCategory.quotientCompQhIso _).inv F ≫ (Functor.associator _ _ _).hom ≫
    whiskerLeft (HomotopyCategory.quotient _ _) α ≫ e.hom

variable {F} in
/-- If a comparison on the homotopy category is invertible on K-flat complexes, then so is the
comparison on complexes that it gives. -/
lemma isIso_comparisonOfHomotopy_app (α : DerivedCategory.Qh ⋙ F ⟶ Uh)
    (hα : ∀ X, CochainComplex.KFlat X.as → IsIso (α.app X))
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) :
    IsIso ((comparisonOfHomotopy e α).app K) := by
  have := hα ((HomotopyCategory.quotient _ _).obj K) hK
  dsimp [comparisonOfHomotopy]
  infer_instance

include Uh e in
/-- Let `U` be a functor on complexes that factors through the homotopy category and inverts the
quasi-isomorphisms between K-flat complexes.  Its left derived functor agrees with it on K-flat
complexes. -/
theorem isIso_app_of_kFlat
    (hUh : ∀ {X Y} (s : X ⟶ Y), HomotopyCategory.quasiIso _ (.up ℤ) s →
      CochainComplex.KFlat X.as → CochainComplex.KFlat Y.as → IsIso (Uh.map s))
    (F : DerivedCategory (ModuleCat.{max u v} R) ⥤ H) (β : DerivedCategory.Q ⋙ F ⟶ U)
    [F.IsLeftDerivedFunctor β (HomologicalComplex.quasiIso _ (.up ℤ))]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat) :
    IsIso (β.app K) := by
  obtain ⟨G, α, -, hα⟩ := exists_isLeftDerivedFunctor_homotopy hUh
  have hβ₀ := isIso_comparisonOfHomotopy_app U Uh e α hα
  have := isLeftDerivedFunctor_of_isIso_on_kFlat U Uh e G (comparisonOfHomotopy e α) hβ₀
  let i := Functor.leftDerivedUnique F G (comparisonOfHomotopy e α) β
    (HomologicalComplex.quasiIso _ (.up ℤ))
  have hi : i.hom.app (DerivedCategory.Q.obj K) ≫ β.app K = (comparisonOfHomotopy e α).app K := by
    simp [i]
  rw [← isIso_comp_left_iff (i.hom.app (DerivedCategory.Q.obj K)), hi]
  exact hβ₀ K hK

include Uh e in
/-- A left derived functor whose comparison is invertible on K-flat complexes remains a left derived
functor after composition with any functor. -/
theorem isLeftDerivedFunctor_postcomp_of_isIso_on_kFlat {E : Type*} [Category* E]
    (β : DerivedCategory.Q ⋙ F ⟶ U)
    (hβ : ∀ K : CochainComplex (ModuleCat.{max u v} R) ℤ, K.KFlat → IsIso (β.app K))
    (G : H ⥤ E) :
    (F ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Q F G).inv ≫ whiskerRight β G)
      (HomologicalComplex.quasiIso _ (.up ℤ)) :=
  isLeftDerivedFunctor_of_isIso_on_kFlat (U ⋙ G) (Uh ⋙ G)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e G) (F ⋙ G) _ fun K hK ↦ by
      have := hβ K hK
      dsimp
      infer_instance

variable {Uh F} in
/-- Let `Uh` be exact.  If a comparison `Qh ⋙ F ⟶ Uh` that respects the shifts is invertible on
K-flat complexes, then `F` is exact: every map of the derived category comes from a map of K-flat
complexes, and the third vertex of a distinguished triangle on it is K-flat. -/
lemma isTriangulated_of_isIso_on_kFlat [Preadditive H] [Limits.HasZeroObject H] [HasShift H ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor H n).Additive] [Pretriangulated H] [F.CommShift ℤ]
    [Uh.CommShift ℤ] [Uh.IsTriangulated] (α : DerivedCategory.Qh ⋙ F ⟶ Uh) [NatTrans.CommShift α ℤ]
    (hα : ∀ X, CochainComplex.KFlat X.as → IsIso (α.app X)) : F.IsTriangulated := by
  let W := HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (.up ℤ)
  let P : ObjectProperty (HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) :=
    fun K ↦ CochainComplex.KFlat K.as
  have : (inclusionLocalizerMorphism W P).HasLeftResolutions := fun X ↦
    have ⟨Y, hY, s, hs⟩ := exists_kFlat_resolution_homotopy X
    ⟨{ X₁ := ⟨Y, hY⟩, w := s, hw := hs }⟩
  have := isLocalizedEquivalence_inclusionLocalizerMorphism W P
  have := hasRightCalculusOfFractions_inverseImage_ι W P
  have : (P.ι ⋙ DerivedCategory.Qh).IsLocalization (W.inverseImage P.ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      (inclusionLocalizerMorphism W P) DerivedCategory.Qh
  have := Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions
    (P.ι ⋙ DerivedCategory.Qh) (W.inverseImage P.ι)
  refine Functor.isTriangulated_of_rightExtension F α fun X Y g ↦ ?_
  obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (P.ι ⋙ DerivedCategory.Qh).mapArrow) (Arrow.mk g)
  obtain ⟨Z, u, v, hT⟩ := Pretriangulated.distinguished_cocone_triangle (P.ι.map a.hom)
  exact ⟨.mk (P.ι.map a.hom) u v, hT, hα _ a.left.property, hα _ a.right.property,
    hα _ (KFlatBifunctor.kFlat_obj₃_of_distTriang (moduleTensorBifunctor.{u, v} R) _ _ _ hT
      a.left.property a.right.property), ⟨ea⟩⟩

end KFlatDerived

end CochainComplex.DerivedTensor

end
