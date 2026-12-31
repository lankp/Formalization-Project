/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxJoin/Shrink.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Shrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.LimitApproxJoin.StepTwo

/-!
# Affine standard opens at a finite stage

Let a quasi-affine scheme be the limit of a cofiltered diagram of quasi-compact quasi-separated
schemes with affine transition morphisms. If finitely many global sections have affine standard
opens which cover it, they lift to a stage with the same property.

## Main results

* `AlgebraicGeometry.exists_stage_affine_basicOpen_cover`: the statement above.
* `AlgebraicGeometry.exists_fin_basicOpen_le_opensRange`: a quasi-compact open of an affine scheme
  is a finite union of standard opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

namespace AlgebraicGeometry

/-- The preimage of a union of standard opens under the spectrum of a ring map is the union of the
standard opens of the images. -/
lemma SpecMap_preimage_iSup_basicOpen {R S : CommRingCat.{u}} (φ : R ⟶ S) {ι : Type v}
    (a : ι → R) :
    Spec.map φ ⁻¹ᵁ (⨆ l, PrimeSpectrum.basicOpen (a l) : (Spec R).Opens) =
      ⨆ l, PrimeSpectrum.basicOpen (φ (a l)) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show (Spec.map φ).base x ∈ _ from hx)
    exact Opens.mem_iSup.mpr ⟨l, hl⟩
  · obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨l, hl⟩

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  (hc : IsLimit c)

include hc in
/-- Finitely many global sections of the limit come from one stage (compare [Stacks, Tag 01Z0]). -/
lemma exists_stage_appTop_π_eq [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {n : ℕ} (g : Fin n → Γ(c.pt, ⊤)) :
    ∃ (i : I) (f : Fin n → Γ(D.obj i, ⊤)), ∀ l, (c.π.app i).appTop (f l) = g l := by
  obtain ⟨hcolim⟩ := nonempty_isColimit_Γ_mapCocone D c hc
  obtain ⟨i, f, hf⟩ := DCAG.FibreProduct.exists_app_eq_fin
    (F := D.op ⋙ Scheme.Γ) (R := Γ(c.pt, ⊤)) (τ := (Scheme.Γ.mapCocone c.op).ι) hcolim g
  exact ⟨i.unop, f, hf⟩

include hc in
/-- If the image of the limit in the spectrum of its sections is the union of the standard opens of
the `g l`, and the `f l` lift the `g l` to a quasi-affine stage, then the image of some later stage
is the union of the standard opens of the transported lifts. -/
lemma exists_map_opensRange_toSpecΓ_eq_iSup_basicOpen
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [c.pt.IsQuasiAffine] {n : ℕ} (g : Fin n → Γ(c.pt, ⊤))
    (haff : ∀ l, IsAffineOpen (c.pt.basicOpen (g l)))
    (hcov : ⨆ l, c.pt.basicOpen (g l) = ⊤)
    (i : I) [(D.obj i).IsQuasiAffine] (f : Fin n → Γ(D.obj i, ⊤))
    (hf : ∀ l, (c.π.app i).appTop (f l) = g l) :
    ∃ (j : I) (fji : j ⟶ i),
      haveI : (D.obj j).IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom (D.map fji)
      (D.obj j).toSpecΓ.opensRange =
        ⨆ l, PrimeSpectrum.basicOpen ((D.map fji).appTop (f l)) := by
  have hE : ∀ {a b : I} (φ : a ⟶ b),
      IsAffineHom ((D ⋙ Scheme.Γ.rightOp ⋙ Scheme.Spec).map φ) := by dsimp; infer_instance
  have hlimE := isLimitOfPreserves (Scheme.Γ.rightOp ⋙ Scheme.Spec) hc
  have hπ : IsAffineHom (show c.pt ⟶ D.obj i from c.π.app i) := isAffineHom_π_app _ _ hc i
  have hU : IsCompact (((D.obj i).toSpecΓ.opensRange : (Spec Γ(D.obj i, ⊤)).Opens) :
      Set (Spec Γ(D.obj i, ⊤))) :=
    isCompact_range (D.obj i).toSpecΓ.base.hom.continuous
  have hV : IsCompact ((⨆ l, PrimeSpectrum.basicOpen (f l) :
      Opens (PrimeSpectrum Γ(D.obj i, ⊤))) : Set (PrimeSpectrum Γ(D.obj i, ⊤))) := by
    rw [Opens.coe_iSup]
    exact isCompact_iUnion fun l ↦ PrimeSpectrum.isCompact_basicOpen (f l)
  have hgf : ∀ l, (PrimeSpectrum.basicOpen ((c.π.app i).appTop (f l)) :
      (Spec Γ(c.pt, ⊤)).Opens) = PrimeSpectrum.basicOpen (g l) := fun l ↦ by rw [hf l]
  have H := (Scheme.preimage_opensRange_toSpecΓ (show c.pt ⟶ D.obj i from c.π.app i)).trans
    (((c.pt.opensRange_toSpecΓ_eq_iSup_basicOpen g haff hcov).trans
      (iSup_congr hgf).symm).trans (SpecMap_preimage_iSup_basicOpen _ f).symm)
  obtain ⟨j, fji, hji⟩ := exists_map_preimage_eq_map_preimage
    (D ⋙ Scheme.Γ.rightOp ⋙ Scheme.Spec) _ hlimE hU hV H
  refine ⟨j, fji, ?_⟩
  have : (D.obj j).IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom (D.map fji)
  have hji' : Spec.map (D.map fji).appTop ⁻¹ᵁ
        ((D.obj i).toSpecΓ.opensRange : (Spec Γ(D.obj i, ⊤)).Opens) =
      Spec.map (D.map fji).appTop ⁻¹ᵁ (⨆ l, PrimeSpectrum.basicOpen (f l) :
        (Spec Γ(D.obj i, ⊤)).Opens) := hji
  exact ((Scheme.preimage_opensRange_toSpecΓ (D.map fji)).symm.trans hji').trans
    (SpecMap_preimage_iSup_basicOpen _ f)

include hc in
/-- If finitely many global sections of the limit have affine basic opens covering it, then some
stage carries lifts of them whose basic opens are affine and cover that stage. -/
lemma exists_stage_affine_basicOpen_cover
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [c.pt.IsQuasiAffine] {n : ℕ} (g : Fin n → Γ(c.pt, ⊤))
    (haff : ∀ l, IsAffineOpen (c.pt.basicOpen (g l)))
    (hcov : ⨆ l, c.pt.basicOpen (g l) = ⊤) :
    ∃ (j : I) (f : Fin n → Γ(D.obj j, ⊤)), (∀ l, (c.π.app j).appTop (f l) = g l) ∧
      (∀ l, IsAffineOpen ((D.obj j).basicOpen (f l))) ∧
      ⨆ l, (D.obj j).basicOpen (f l) = ⊤ := by
  have hlift {a b : I} (uab : a ⟶ b) {x : Γ(D.obj b, ⊤)} {l}
      (h : (c.π.app b).appTop x = g l) : (c.π.app a).appTop ((D.map uab).appTop x) = g l := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, c.w uab, h]
  obtain ⟨i₀, hi₀⟩ := Scheme.exists_isQuasiAffine_of_isLimit D c hc
  obtain ⟨i₁, f₁, hf₁⟩ := exists_stage_appTop_π_eq D c hc g
  obtain ⟨i, u₀, u₁, -⟩ := IsCofilteredOrEmpty.cone_objs i₀ i₁
  have : (D.obj i).IsQuasiAffine :=
    have := hi₀
    Scheme.IsQuasiAffine.of_isAffineHom (D.map u₀)
  set f₂ : Fin n → Γ(D.obj i, ⊤) := fun l ↦ (D.map u₁).appTop (f₁ l)
  obtain ⟨j, fji, hj⟩ := exists_map_opensRange_toSpecΓ_eq_iSup_basicOpen D c hc g haff hcov i f₂
    fun l ↦ hlift u₁ (hf₁ l)
  have : (D.obj j).IsQuasiAffine := Scheme.IsQuasiAffine.of_isAffineHom (D.map fji)
  set f₃ : Fin n → Γ(D.obj j, ⊤) := fun l ↦ (D.map fji).appTop (f₂ l)
  refine ⟨j, f₃, fun l ↦ ?_, fun l ↦ ?_, ?_⟩
  · exact hlift fji (hlift u₁ (hf₁ l))
  · exact (D.obj j).isAffineOpen_basicOpen_of_basicOpen_le_opensRange _
      (hj.ge.trans' (le_iSup (fun l ↦ PrimeSpectrum.basicOpen (f₃ l)) l))
  · refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    have hx : (D.obj j).toSpecΓ.base x ∈ (D.obj j).toSpecΓ.opensRange := ⟨x, rfl⟩
    rw [hj] at hx
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hx
    exact ⟨l, ((D.obj j).toSpecΓ_preimage_basicOpen (f₃ l)).le hl⟩

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- A quasi-compact open subscheme of an affine scheme is a finite union of standard opens. -/
lemma exists_fin_basicOpen_le_opensRange {V Y : Scheme.{u}} [IsAffine Y] (jVY : V ⟶ Y)
    [IsOpenImmersion jVY] [CompactSpace V] :
    ∃ (n : ℕ) (g : Fin n → Γ(Y, ⊤)), (∀ l, Y.basicOpen (g l) ≤ jVY.opensRange) ∧
      jVY.opensRange ≤ ⨆ l, Y.basicOpen (g l) := by
  classical
  obtain ⟨κ, hκ, a, heq⟩ := (isBasis_basicOpen Y).exists_iSup_eq_of_isCompact jVY.opensRange
    (isCompact_range jVY.continuous)
  have : Fintype κ := Fintype.ofFinite κ
  refine ⟨Fintype.card κ, fun l ↦ a ((Fintype.equivFin κ).symm l), fun l ↦ ?_, ?_⟩
  · rw [heq]
    exact le_iSup (fun k ↦ Y.basicOpen (a k)) _
  · rw [heq]
    refine iSup_le fun k ↦ le_iSup_of_le (Fintype.equivFin κ k) ?_
    simp

end AlgebraicGeometry
