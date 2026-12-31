/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Preliminaries.SitesAndSheaves.QuasiCompact.FilteredColimitSections
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-compact objects and the sheaves that they represent

Let `h_U^#` be the sheaf associated to the presheaf that the object `U` of a site represents.

## Main results

* `DCAG.Sites.QuasiCompactCriterion.isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff`: a
  family `X i ⟶ S` generates a covering sieve if and only if `∐ h_{X i}^# ⟶ h_S^#` is a
  surjection.
* `CategoryTheory.GrothendieckTopology.isQuasiCompactObject_iff_isQuasiCompact_sheafifiedYoneda`:
  `U` is quasi-compact if and only if `h_U^#` is.

## References

* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
* [Stacks Project, Tag 0D06](https://stacks.math.columbia.edu/tag/0D06)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace DCAG.Sites.QuasiCompactCriterion

section Fac

variable {F₁ F₂ F₃ : Sheaf J (Type max u v)} {f₁ : F₁ ⟶ F₂} {f₂ : F₂ ⟶ F₃} {f₃ : F₁ ⟶ F₃}

/-- If `f₁` is a surjection of sheaves of sets, then `f₁ ≫ f₂` is a surjection if and only if `f₂`
is. -/
private lemma isLocallySurjective_iff_of_fac (fac : f₁ ≫ f₂ = f₃) [Sheaf.IsLocallySurjective f₁] :
    Sheaf.IsLocallySurjective f₃ ↔ Sheaf.IsLocallySurjective f₂ := by
  refine Presheaf.isLocallySurjective_iff_of_fac J (f₁ := f₁.hom) (f₃ := f₃.hom) ?_
  rw [← ObjectProperty.FullSubcategory.comp_hom, fac]

end Fac

/-- A family of morphisms `X i ⟶ S` generates a covering sieve of `S` if and only if `∐ h_{X i}^# ⟶
h_S^#` is a surjection of sheaves of sets. -/
lemma isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff {S : C} {ι : Type max u v}
    {X : ι → C} (p : ∀ i, X i ⟶ S) :
    Sheaf.IsLocallySurjective (Limits.Sigma.desc fun i ↦ (Sheaf.sheafifiedYoneda J).map (p i)) ↔
      Sieve.ofArrows X p ∈ J S := by
  have fac :
    (sigmaComparison (presheafToSheaf J (Type max u v)) fun i ↦ uliftYoneda.{u}.obj (X i)) ≫
        (presheafToSheaf J (Type max u v)).map
          (Limits.Sigma.desc fun i ↦ uliftYoneda.{u}.map (p i)) =
      Limits.Sigma.desc fun i ↦ (Sheaf.sheafifiedYoneda J).map (p i) :=
    sigmaComparison_map_desc _ _ _ _
  exact
    (isLocallySurjective_iff_of_fac fac).trans
      ((Presheaf.isLocallySurjective_presheafToSheaf_map_iff J
            (Limits.Sigma.desc fun i ↦ uliftYoneda.{u}.map (p i))).trans
        (J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map p).symm)

/-- Let `p : F ⟶ h_U^#`, and let the section `t` of `F` over `V` be mapped by `p` to the section
given by `g : V ⟶ U`. Then the morphism `h_W^# ⟶ F` given by the restriction of `t` along `h : W ⟶
V` is mapped by `p` to the morphism given by `h ≫ g`. -/
private lemma comp_eq_sheafifiedYoneda_map {F : Sheaf J (Type max u v)} {W V U : C}
    {p : F ⟶ (Sheaf.sheafifiedYoneda J).obj U} {g : V ⟶ U} {t : F.obj.obj (op V)}
    (ht :
      p.hom.app (op V) t =
        ((Sheaf.sheafifiedYoneda J).obj U).obj.map g.op (Sheaf.tautologicalSection J U))
    (h : W ⟶ V) :
    (Sheaf.sectionEquiv J).symm (F.obj.map h.op t) ≫ p =
      (Sheaf.sheafifiedYoneda J).map (h ≫ g) := by
  apply (Sheaf.sectionEquiv J).injective
  rw [Sheaf.sectionEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply, ht, ←
    Functor.map_comp_apply, ← op_comp, Sheaf.map_op_tautologicalSection]

end DCAG.Sites.QuasiCompactCriterion

namespace CategoryTheory.GrothendieckTopology

open DCAG.Sites.QuasiCompactCriterion in
/-- An object `U` of a site is quasi-compact if and only if the sheaf of sets `h_U^#` is
quasi-compact. -/
@[stacks 0D06 "An object of a site is quasi-compact if and only if the sheafification of the
  presheaf it represents is a quasi-compact object of the topos of sheaves of sets.", sga
    "4 VI 1.2"]
theorem isQuasiCompactObject_iff_isQuasiCompact_sheafifiedYoneda {C : Type u}
    [Category.{v} C] (J : GrothendieckTopology C) (U : C) :
    J.IsQuasiCompactObject U ↔ Sheaf.IsQuasiCompact ((Sheaf.sheafifiedYoneda J).obj U) := by
  refine ⟨fun hU I G f hf ↦ ?_, fun h2 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨T, hT, hloc⟩ := (Sheaf.isLocallySurjective_sigmaDesc_iff f).1 hf
      (Sheaf.tautologicalSection J U)
    obtain ⟨𝒲, hfin, h𝒲, 𝒱, φ, h𝒱⟩ :=
      DCAG.Sites.FilteredColimitSections.exists_finite_family_of_isQuasiCompactObject hU hT
    choose i t ht using fun b : 𝒲.I₀ ↦ hloc (𝒲.f b) (h𝒲 b)
    refine ⟨Set.range i, Set.finite_range i, Sheaf.isLocallySurjective_of_sigmaDesc_fac
      ((isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff 𝒱.f).2 h𝒱)
      (fun b ↦ (Sheaf.sectionEquiv J).symm ((G _).obj.map (φ.h₀ b).op (t (φ.s₀ b))) ≫
        Limits.Sigma.ι (fun j : Set.range i ↦ G (j : I)) ⟨_, φ.s₀ b, rfl⟩) fun b ↦ ?_⟩
    rw [Category.assoc, Sigma.ι_comp_desc, comp_eq_sheafifiedYoneda_map (ht (φ.s₀ b)) (φ.h₀ b),
      φ.w₀ b]
  · obtain ⟨T, hTfin, hTls⟩ :=
      h2 𝒰.I₀ (fun i ↦ (Sheaf.sheafifiedYoneda J).obj (𝒰.X i))
        (fun i ↦ (Sheaf.sheafifiedYoneda J).map (𝒰.f i))
        ((isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff 𝒰.f).2 h𝒰)
    refine
      ⟨{ I₀ := T, X := fun j ↦ 𝒰.X j.1, f := fun j ↦ 𝒰.f j.1 },
        { s₀ := fun j ↦ j.1, h₀ := fun _ ↦ 𝟙 _, w₀ := fun _ ↦ Category.id_comp _ },
        (isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff fun j : T ↦ 𝒰.f j.1).1 hTls, ?_⟩
    simpa using hTfin

end CategoryTheory.GrothendieckTopology
