/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.CofanComplement
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FreeModuleOfSectionsBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SplitQuotientComplementAffineSpace
public import SchemeTheory.Schemes.Modules.UnitScalar
public import SchemeTheory.Varieties.NumericalIntersection

/-!
# Homogeneous coordinates on the projective space over a scheme

The projective space over a scheme $X$ is the projective bundle of a free module with basis $I$. The
generators give the sections $x_i$ of $\mathcal{O}(1)$. A morphism to the open subset $x_j \ne 0$ is
given by the functions $x_i/x_j$, and these open subsets cover.

## Main definitions

* `DCAG.RelativeProj.coordinateSection`, `DCAG.RelativeProj.coordinateOpen`: the sections and
  the open subsets.
* `DCAG.RelativeProj.affineCoordinate`: the functions $x_i/x_j$ of a morphism.

## Main results

* `DCAG.RelativeProj.exists_affineCoordinate_eq`, `DCAG.RelativeProj.eq_of_affineCoordinate_eq`:
  a morphism to $x_j \ne 0$ exists for given coordinates and is determined by them.
* `DCAG.RelativeProj.affineCoordinate_mul_affineCoordinate`: the change of coordinates.
* `DCAG.RelativeProj.exists_mem_coordinateOpen`: the open subsets cover.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Opposite

universe u

namespace DCAG.RelativeProj

variable {X T : Scheme.{u}} {I : Type u} [DecidableEq I] (j : I)

variable (X I) in
/-- The free module as a coproduct of copies of the structure sheaf. -/
abbrev Scheme.freeSheafCofan : Cofan fun _ : I ↦ Scheme.unitModule X :=
  SheafOfModules.freeCofan (R := X.ringCatSheaf) I

/-- The projection of the free module that omits the `j`-th generator. -/
def Scheme.freeSheafOmit : freeModule (T := X) I ⟶ freeModule (T := X) {i // i ≠ j} :=
  Cofan.toComplement j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) (SheafOfModules.isColimitFreeCofan I)

/-- The splitting of the free module in the `j`-th generator and the others. -/
def UnitSplitting.ofFreeSheaf : UnitSplitting (Scheme.freeSheafOmit (X := X) j) where
  σ := (Scheme.freeSheafCofan X I).inj j
  τ := Cofan.toSummand j (c := Scheme.freeSheafCofan X I) (SheafOfModules.isColimitFreeCofan I)
  σ' := Cofan.ofComplement j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) (SheafOfModules.isColimitFreeCofan _)
  hsplit := Cofan.toSummand_add_toComplement j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) _ _
  hσu := Cofan.inj_toComplement_self j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) _
  hστ := Cofan.inj_toSummand_self j (c := Scheme.freeSheafCofan X I) _
  hσ'τ := Cofan.ofComplement_toSummand j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) _ _
  hσ'u := Cofan.ofComplement_toComplement j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) _ _

/-- The projection that omits a generator is an epimorphism. -/
instance epi_freeSheafOmit : Epi (Scheme.freeSheafOmit (X := X) j) :=
  epi_of_epi_fac (UnitSplitting.ofFreeSheaf j).hσ'u

/-- The free module is quasi-coherent. -/
instance isQuasicoherent_freeSheaf : (freeModule (T := X) I).IsQuasicoherent := inferInstance

/-- The `i`-th generator of the free module. -/
def Scheme.freeSheafInj (i : I) : Scheme.unitModule X ⟶ freeModule (T := X) I :=
  (Scheme.freeSheafCofan X I).inj i

/-- The basis of the free module without the `j`-th generator. -/
def Scheme.freeSheafOmitBasis : SheafOfModules.free (R := X.ringCatSheaf) {i // i ≠ j} ≅
    freeModule (T := X) {i // i ≠ j} :=
  Iso.refl _

theorem basisMap_freeSheafOmitBasis (i : {i // i ≠ j}) :
    UnitSplitting.basisMap (Scheme.freeSheafOmitBasis (X := X) j) i ≫
    (UnitSplitting.ofFreeSheaf j).σ' = Scheme.freeSheafInj i.1 := by
  have h : UnitSplitting.basisMap (Scheme.freeSheafOmitBasis (X := X) j) i =
      (Scheme.freeSheafCofan X {i // i ≠ j}).inj i :=
    Category.comp_id _
  rw [h]
  exact Cofan.inj_ofComplement j (c := Scheme.freeSheafCofan X I)
    (c' := Scheme.freeSheafCofan X {i // i ≠ j}) _ i

/-- The section $x_i$ of $\mathcal{O}(1)$. -/
def coordinateSection (i : I) : Scheme.unitModule (projectiveBundle X (freeModule (T := X) I)) ⟶
    tautologicalDatumTwist (freeModule (T := X) I) := hyperplaneSectionHom (Scheme.freeSheafInj i)

variable (X) in
/-- The open subset on which $x_j$ does not vanish. It is an abbreviation for the open subset of the
splitting, so that its lemmas apply. -/
abbrev coordinateOpen : (projectiveBundle X (freeModule (T := X) I)).Opens :=
  splitQuotientComplement (Scheme.freeSheafOmit j)

/-- The coordinates $x_i/x_j$ of a morphism into the open subset $x_j \ne 0$. -/
def affineCoordinate (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j) (i : I) : Γ(T, ⊤) :=
  if hi : i = j then 1 else
    (UnitSplitting.ofFreeSheaf j).splitCoordVector (Scheme.freeSheafOmitBasis j) f hf ⟨i, hi⟩

/-- The trivialization of $f^*\mathcal{O}(1)$ by $x_j$. -/
def coordinateTrivialization (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j) :
    Scheme.unitModule T ≅
    (Scheme.Modules.pullback f).obj (tautologicalDatumTwist (freeModule (T := X) I)) :=
  (Scheme.Modules.pullbackUnitIso (f ≫ projectiveBundleToBase X _)).symm ≪≫
    (UnitSplitting.ofFreeSheaf j).splitHyperplaneIso f rfl hf

/-- The pullback along `f` of the section of $\mathcal{O}(1)$ given by a section `σ` of `F` is the
image of `σ` in the quotient that `f` classifies. -/
theorem pullbackUnitIso_inv_comp_map_hyperplaneSectionHom {F : X.Modules} [F.IsQuasicoherent]
    (σ : Scheme.unitModule X ⟶ F) (f : T ⟶ projectiveBundle X F) :
    (Scheme.Modules.pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map
        (hyperplaneSectionHom σ) =
      (Scheme.Modules.pullbackUnitIso (f ≫ projectiveBundleToBase X F)).inv ≫
        (Scheme.Modules.pullback (f ≫ projectiveBundleToBase X F)).map σ ≫
        (tautologicalDatum F).overQuotientMap f rfl := by
  have n₁ := (Scheme.Modules.pullbackComp f (projectiveBundleToBase X F)).inv.naturality σ
  simp only [Functor.comp_map] at n₁
  have hU := Scheme.Modules.pullbackUnitIso_comp f (projectiveBundleToBase X F)
  have hU' : (Scheme.Modules.pullbackUnitIso (f ≫ projectiveBundleToBase X F)).inv ≫
      (Scheme.Modules.pullbackComp f (projectiveBundleToBase X F)).inv.app (Scheme.unitModule X) =
      (Scheme.Modules.pullbackUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map
          (Scheme.Modules.pullbackUnitIso (projectiveBundleToBase X F)).inv := by
    rw [Iso.inv_comp_eq, ← hU]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [pullback_map_hyperplaneSectionHom, TautologicalDatum.overQuotientMap]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp]
  rw [reassoc_of% n₁, reassoc_of% hU', ← Functor.map_comp]
  exact congrArg ((Scheme.Modules.pullbackUnitIso f).inv ≫ ·) ((Functor.map_comp _ _ _).trans
    (congrArg ((Scheme.Modules.pullback f).map _ ≫ ·) (Functor.map_comp _ _ _)))

/-- In the trivialization of $f^*\mathcal{O}(1)$ by $x_j$ the section $x_i$ is the function
$x_i/x_j$. -/
theorem pullback_map_coordinateSection (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j) (i : I) :
    (Scheme.Modules.pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map (coordinateSection i) =
      Scheme.unitScalar (affineCoordinate j f hf i) ≫ (coordinateTrivialization j f hf).hom := by
  rw [coordinateSection, pullbackUnitIso_inv_comp_map_hyperplaneSectionHom, affineCoordinate]
  split_ifs with hi
  · subst hi
    exact ((congrArg (· ≫ _) Scheme.unitScalar_one).trans (Category.id_comp _)).symm
  · have h1 := (basisMap_freeSheafOmitBasis (X := X) j ⟨i, hi⟩).symm
    have h2 := (UnitSplitting.ofFreeSheaf j).map_σ'_comp_overQuotientMap f rfl hf
    have h3 : (Scheme.Modules.pullbackUnitIso (f ≫ projectiveBundleToBase X _)).inv ≫
        (Scheme.Modules.pullback (f ≫ projectiveBundleToBase X _)).map
          (UnitSplitting.basisMap (Scheme.freeSheafOmitBasis j) ⟨i, hi⟩) ≫
          (UnitSplitting.ofFreeSheaf j).splitCoordMap f rfl hf =
        Scheme.unitScalar ((UnitSplitting.ofFreeSheaf j).splitCoordVector
          (Scheme.freeSheafOmitBasis j) f hf ⟨i, hi⟩) :=
      (UnitSplitting.unitHomEquivTop_app_top_eq_self _).symm
    rw [h1, Functor.map_comp, Category.assoc, h2, ← h3]
    simp only [Category.assoc]
    exact congrArg (fun φ ↦ _ ≫ _ ≫ _ ≫ _ ≫ φ) (UnitSplitting.splitHyperplaneIso_hom ..).symm

theorem affineCoordinate_self (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j) :
    affineCoordinate j f hf j = 1 := dite_eq_left rfl

/-- The coordinates of a composition are the pullbacks of the coordinates. -/
theorem affineCoordinate_comp {T' : Scheme.{u}} (k : T' ⟶ T)
    (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j)
    (hf' : Set.range (k ≫ f).base ⊆ coordinateOpen X j) (i : I) :
    affineCoordinate j (k ≫ f) hf' i = k.appTop (affineCoordinate j f hf i) := by
  rw [affineCoordinate, affineCoordinate]
  split_ifs with hi
  · exact (map_one _).symm
  · exact (UnitSplitting.ofFreeSheaf j).splitCoordVector_comp _ k f hf hf' _

/-- A morphism into the open subset with given coordinates. -/
theorem exists_affineCoordinate_eq (g : T ⟶ X) (c : I → Γ(T, ⊤)) (hc : c j = 1) :
    ∃ (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j),
      f ≫ projectiveBundleToBase X _ = g ∧ ∀ i, affineCoordinate j f hf i = c i := by
  refine ⟨(UnitSplitting.ofFreeSheaf j).splitClassifyingMorphism g
    (UnitSplitting.ofCoordVector (Scheme.freeSheafOmitBasis j) g fun i ↦ c i.1),
    (UnitSplitting.ofFreeSheaf j).range_splitClassifyingMorphism_subset g _,
    (UnitSplitting.ofFreeSheaf j).splitClassifyingMorphism_comp g _, fun i ↦ ?_⟩
  rw [affineCoordinate]
  split_ifs with hi
  · rw [hi, hc]
  · rw [UnitSplitting.splitCoordVector_splitClassifyingMorphism]

/-- Two morphisms into the open subset with the same coordinates are equal. -/
theorem eq_of_affineCoordinate_eq (f₁ f₂ : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (h : f₁ ≫ projectiveBundleToBase X _ = f₂ ≫ projectiveBundleToBase X _)
    (hf₁ : Set.range f₁.base ⊆ coordinateOpen X j) (hf₂ : Set.range f₂.base ⊆ coordinateOpen X j)
    (hc : ∀ i, affineCoordinate j f₁ hf₁ i = affineCoordinate j f₂ hf₂ i) : f₁ = f₂ := by
  refine (UnitSplitting.ofFreeSheaf j).eq_of_splitCoordVector_eq
    (Scheme.freeSheafOmitBasis j) f₁ f₂ h hf₁ hf₂ (funext fun i ↦ ?_)
  have := hc i.1
  rwa [affineCoordinate, affineCoordinate, dite_eq_right i.2, dite_eq_right i.2] at this

/-- The change of coordinates: $(x_i/x_j)(x_j/x_{j'}) = x_i/x_{j'}$. -/
theorem affineCoordinate_mul_affineCoordinate (j' : I)
    (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j)
    (hf' : Set.range f.base ⊆ coordinateOpen X j') (i : I) :
    affineCoordinate j f hf i * affineCoordinate j' f hf' j = affineCoordinate j' f hf' i := by
  apply Scheme.unitScalar_injective
  rw [← Scheme.unitScalar_comp, ← cancel_mono (coordinateTrivialization j' f hf').hom,
    Category.assoc, ← pullback_map_coordinateSection j' f hf' j,
    pullback_map_coordinateSection j f hf j, affineCoordinate_self, Scheme.unitScalar_one,
    Category.id_comp, ← pullback_map_coordinateSection j f hf i,
    pullback_map_coordinateSection j' f hf' i]

/-- Where $x_i/x_j$ is a unit, the morphism lands in the open subset $x_i \ne 0$. -/
theorem range_subset_coordinateOpen_of_isUnit (f : T ⟶ projectiveBundle X (freeModule (T := X) I))
    (hf : Set.range f.base ⊆ coordinateOpen X j) (i : I) (h : IsUnit (affineCoordinate j f hf i)) :
    Set.range f.base ⊆ coordinateOpen X i := by
  have h1 := pullback_map_coordinateSection j f hf i
  rw [coordinateSection, pullbackUnitIso_inv_comp_map_hyperplaneSectionHom] at h1
  obtain ⟨c, hc⟩ := h
  have : IsIso (Scheme.unitScalar (affineCoordinate j f hf i)) :=
    ⟨Scheme.unitScalar ↑c⁻¹, by rw [← hc, Scheme.unitScalar_comp, Units.mul_inv,
      Scheme.unitScalar_one],
      by rw [← hc, Scheme.unitScalar_comp, Units.inv_mul, Scheme.unitScalar_one]⟩
  rw [← (UnitSplitting.ofFreeSheaf i).isIso_splitHyperplaneMap_iff f rfl]
  have h2 :
      (Scheme.Modules.pullbackUnitIso (f ≫ projectiveBundleToBase X (freeModule (T := X) I))).inv ≫
      (UnitSplitting.ofFreeSheaf i).splitHyperplaneMap f rfl =
      Scheme.unitScalar (affineCoordinate j f hf i) ≫ (coordinateTrivialization j f hf).hom := h1
  have h3 :
      IsIso ((Scheme.Modules.pullbackUnitIso
        (f ≫ projectiveBundleToBase X (freeModule (T := X) I))).inv ≫
      (UnitSplitting.ofFreeSheaf i).splitHyperplaneMap f rfl) := by
    rw [h2]
    exact this.comp_isIso' (coordinateTrivialization j f hf).isIso_hom
  exact IsIso.of_isIso_comp_left (Scheme.Modules.pullbackUnitIso _).inv _

/-- Every point has a coordinate which does not vanish. -/
theorem exists_mem_coordinateOpen (y : projectiveBundle X (freeModule (T := X) I)) :
    ∃ j, y ∈ coordinateOpen X j := by
  refine not_forall_not.1 fun h ↦ ?_
  let P := projectiveBundle X (freeModule (T := X) I)
  let f := P.fromSpecResidueField y
  let q := (tautologicalDatum (freeModule (T := X) I)).overQuotientMap f rfl
  have hq : Epi q := (tautologicalDatum (freeModule (T := X) I)).epi_overQuotientMap f rfl
  have h0 (i : I) : (Scheme.Modules.pullback (f ≫ projectiveBundleToBase X _)).map
      (Scheme.freeSheafInj i) ≫ q = 0 := by
    have h1 : (Scheme.Modules.pullback f).map
        (hyperplaneSectionHom (Scheme.freeSheafInj (X := X) i)) = 0 := by
      rw [← unitHomEquivTop_hyperplaneSection]
      by_contra hne
      exact h i ((nonvanishingLocus_hyperplaneSection (Scheme.freeSheafOmit i)
        (UnitSplitting.ofFreeSheaf i).σ (UnitSplitting.ofFreeSheaf i).τ
        (UnitSplitting.ofFreeSheaf i).σ' (UnitSplitting.ofFreeSheaf i).hsplit
          (UnitSplitting.ofFreeSheaf i).hσu).subset
        (Scheme.Modules.mem_nonvanishingLocus_of_pullback_fromSpecResidueField_ne_zero _ _ y hne))
    have h2 := pullbackUnitIso_inv_comp_map_hyperplaneSectionHom (Scheme.freeSheafInj (X := X) i) f
    rw [h1, comp_zero] at h2
    exact (Preadditive.IsIso.comp_left_eq_zero _ _).mp h2.symm
  have hq0 : q = 0 := by
    refine Cofan.IsColimit.hom_ext (UnitSplitting.isColimitPullbackBasis
      (Iso.refl (freeModule (T := X) I)) (f ≫ projectiveBundleToBase X _)) _ _ fun i ↦ ?_
    have hb : UnitSplitting.basisMap (Iso.refl (freeModule (T := X) I)) i =
        Scheme.freeSheafInj i := Category.comp_id _
    exact (hb ▸ h0 i).trans comp_zero.symm
  have := isInvertible_tautologicalDatumTwist (freeModule (T := X) I)
  have hL := AlgebraicGeometry.isInvertible_pullbackObj f
      (tautologicalDatumTwist (freeModule (T := X) I))
  exact @Scheme.Modules.not_isZero_of_isInvertible _ _ _ hL
    (@IsZero.of_epi_eq_zero _ _ _ _ _ q hq hq0)

end DCAG.RelativeProj
