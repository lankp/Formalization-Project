/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/ShrinkInstances.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/ChartingLeg.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.Exists
public import SchemeTheory.LimitsOfSchemes.LimitApproxFunctor.Shrinking

/-!
# The stages of an overlap and the spectra of fibre products

When a scheme is written as a limit of schemes of finite type over the integers
([Stacks, Tag 07RN]), models `W_k` of an overlap with sections over a ring `R`, and a ring map
`B ⟶ R`, give morphisms `W_k ⟶ Spec Γ(W_k, ⊤) ⟶ Spec (B ×_R Γ(W_k, ⊤))`. Sections of the added
affine open whose standard opens cover the overlap lift to a stage, where their standard opens are
affine and cover the model.

## Main results

* `AlgebraicGeometry.toSpecΓ_comp_SpecMap_snd_naturality`: the morphisms are natural.
* `AlgebraicGeometry.opensRange_toSpecΓ_comp_SpecMap_snd`: their images.
* `AlgebraicGeometry.exists_stage_affine_basicOpen_cover_of_opensRange`: the family at a stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ v₂ w₁ w₂ u

namespace AlgebraicGeometry

variable {J : Type w₁} [Category.{v₁} J] {K : Type w₂} [Category.{v₂} K] (E : J ⥤ K)
  (D : K ⥤ Scheme.{u})

/-- Affine transition morphisms survive precomposition. -/
instance isAffineHom_comp_map [∀ {a b : K} (f : a ⟶ b), IsAffineHom (D.map f)] {a b : J}
    (f : a ⟶ b) : IsAffineHom ((E ⋙ D).map f) :=
  inferInstanceAs (IsAffineHom (D.map (E.map f)))

/-- Local finite type over the terminal scheme survives precomposition. -/
instance locallyOfFiniteType_terminal_from_comp_obj
    [∀ a, LocallyOfFiniteType (terminal.from (D.obj a))] (a : J) :
    LocallyOfFiniteType (terminal.from ((E ⋙ D).obj a)) :=
  inferInstanceAs (LocallyOfFiniteType (terminal.from (D.obj (E.obj a))))

/-- Quasi-compactness over the terminal scheme survives precomposition. -/
instance quasiCompact_terminal_from_comp_obj
    [∀ a, QuasiCompact (terminal.from (D.obj a))] (a : J) :
    QuasiCompact (terminal.from ((E ⋙ D).obj a)) :=
  inferInstanceAs (QuasiCompact (terminal.from (D.obj (E.obj a))))

end AlgebraicGeometry

namespace AlgebraicGeometry

variable {K : Type u} [Preorder K] {Dw : Kᵒᵈ ⥤ Scheme.{u}} {R B : CommRingCat.{u}}
  (τ₀ : Dw.op ⋙ Scheme.Γ ⟶ (Functor.const (Kᵒᵈ)ᵒᵖ).obj R) (s : B ⟶ R)

/-- The morphisms from the stages to the spectra of the fibre products are compatible with the
transition morphisms. -/
lemma toSpecΓ_comp_SpecMap_snd_naturality {k k' : K} (h : k ≤ k') :
    Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫
        ((Dw.obj (OrderDual.toDual k)).toSpecΓ ≫
          Spec.map (DCAG.FibreProduct.snd s (τ₀.app (op (OrderDual.toDual k))))) =
      ((Dw.obj (OrderDual.toDual k')).toSpecΓ ≫
          Spec.map (DCAG.FibreProduct.snd s (τ₀.app (op (OrderDual.toDual k'))))) ≫
        Spec.map (DCAG.FibreProduct.diagramMap (Dw.op ⋙ Scheme.Γ) τ₀ s
          ((homOfLE (OrderDual.toDual_le_toDual.mpr h)).op)) := by
  have hring : DCAG.FibreProduct.diagramMap (Dw.op ⋙ Scheme.Γ) τ₀ s
        ((homOfLE (OrderDual.toDual_le_toDual.mpr h)).op) ≫
          DCAG.FibreProduct.snd s (τ₀.app (op (OrderDual.toDual k'))) =
      DCAG.FibreProduct.snd s (τ₀.app (op (OrderDual.toDual k))) ≫
        (Dw.map (homOfLE (OrderDual.toDual_le_toDual.mpr h))).appTop :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      DCAG.FibreProduct.snd_diagramMap (Dw.op ⋙ Scheme.Γ) τ₀ s
        ((homOfLE (OrderDual.toDual_le_toDual.mpr h)).op) x
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc]
  exact congrArg (fun m ↦ (Dw.obj (OrderDual.toDual k')).toSpecΓ ≫ m)
    (((Spec.map_comp _ _).symm.trans (congrArg Spec.map hring).symm).trans (Spec.map_comp _ _))

/-- The localizations of the fibre-product rings at the charting family are of finite type over the
integers. -/
lemma finiteType_localization_away_charting
    [∀ a : Kᵒᵈ, LocallyOfFiniteType (terminal.from (Dw.obj a))]
    (A : K → Type u) [∀ k, CommRing (A k)]
    (γ : ∀ k : K, Dw.obj (OrderDual.toDual k) ⟶ Spec (.of (A k)))
    (hoi : ∀ k : K, IsOpenImmersion (γ k)) {n : ℕ} (b : ∀ k : K, Fin n → A k)
    (hrU : ∀ (k : K) (l : Fin n),
      (PrimeSpectrum.basicOpen (b k l) : (Spec (.of (A k))).Opens) ≤ (γ k).opensRange)
    (k : K) (l : Fin n) :
    Algebra.FiniteType ℤ (Localization.Away (b k l)) :=
  have := hoi k
  finiteType_localization_away_of_basicOpen_le (γ k) (b k l) (hrU k l)

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- If two open immersions have the same image and their composites with a morphism are open
immersions, the composites have the same image. -/
lemma opensRange_comp_congr {X X' Y Z : Scheme.{u}} (a : X ⟶ Y) (a' : X' ⟶ Y) (b : Y ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion a'] [IsOpenImmersion (a ≫ b)]
    [IsOpenImmersion (a' ≫ b)] (h : a.opensRange = a'.opensRange) :
    (a ≫ b).opensRange = (a' ≫ b).opensRange := by
  have h' : Set.range a.base = Set.range a'.base :=
    congrArg (fun U : Y.Opens ↦ (U : Set Y)) h
  refine Opens.ext ?_
  change Set.range (a ≫ b).base = Set.range (a' ≫ b).base
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp]
  rw [Set.range_comp, Set.range_comp, h']

/-- At a quasi-affine stage covered by the affine standard opens of lifts `f` of the `s (g l)`, the
image in the spectrum of the fibre product is the union of the standard opens of the pairs. -/
lemma opensRange_toSpecΓ_comp_SpecMap_snd {J : Type u} [Category.{u} J]
    {D : J ⥤ Scheme.{u}} {R : CommRingCat.{u}}
    (τ : D.op ⋙ Scheme.Γ ⟶ (Functor.const Jᵒᵖ).obj R) {B : CommRingCat.{u}} (s : B ⟶ R)
    (j : J) [(D.obj j).IsQuasiAffine] {n : ℕ} (g : Fin n → B) (f : Fin n → Γ(D.obj j, ⊤))
    (hf : ∀ l, τ.app (op j) (f l) = s (g l))
    (hloc : ∀ l, Function.Bijective (Localization.awayMap s.hom (g l)))
    (haff : ∀ l, IsAffineOpen ((D.obj j).basicOpen (f l)))
    (hcov : ⨆ l, (D.obj j).basicOpen (f l) = ⊤) :
    haveI := isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd τ s j g f hf hloc hcov
    ((D.obj j).toSpecΓ ≫ Spec.map (DCAG.FibreProduct.snd s (τ.app (op j)))).opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (DCAG.FibreProduct.mk s (τ.app (op j)) (g l) (f l)
          (hf l).symm) :
        (Spec (DCAG.FibreProduct.obj s (τ.app (op j)))).Opens) := by
  have := isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd τ s j g f hf hloc hcov
  have hoi : IsOpenImmersion
      ((⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec Γ(D.obj j, ⊤)).Opens).ι ≫
        Spec.map (DCAG.FibreProduct.snd s (τ.app (op j)))) :=
    isOpenImmersion_spec_fibreProduct_of_app_eq τ s g (op j) f hf hloc
  have heq : (D.obj j).toSpecΓ.opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec Γ(D.obj j, ⊤)).Opens) :=
    Scheme.opensRange_toSpecΓ_eq_iSup_basicOpen _ f haff hcov
  refine (opensRange_comp_congr (D.obj j).toSpecΓ
    (⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec Γ(D.obj j, ⊤)).Opens).ι
    (Spec.map (DCAG.FibreProduct.snd s (τ.app (op j))))
    (heq.trans (Scheme.Opens.opensRange_ι _).symm)).trans ?_
  exact opensRange_iSup_basicOpen_comp_SpecMap_snd s (τ.app (op j)) g f
    (fun l ↦ (hf l).symm) hloc hoi

/-- If the standard opens of sections `g l` of `Y` cover the overlap, some stage carries lifts of
them whose standard opens are affine and cover it. -/
lemma exists_stage_affine_basicOpen_cover_of_opensRange {J : Type u} [Category.{u} J]
    [IsCofiltered J] (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : J} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {Y : Scheme.{u}} [IsAffine Y] (jVY : c.pt ⟶ Y) [IsOpenImmersion jVY]
    {n : ℕ} (g : Fin n → Γ(Y, ⊤)) (hin : ∀ l, Y.basicOpen (g l) ≤ jVY.opensRange)
    (hcover : jVY.opensRange ≤ ⨆ l, Y.basicOpen (g l)) :
    ∃ (j : J) (f : Fin n → Γ(D.obj j, ⊤)),
      (∀ l, (c.π.app j).appTop (f l) = jVY.appTop (g l)) ∧
        (∀ l, IsAffineOpen ((D.obj j).basicOpen (f l))) ∧
        ⨆ l, (D.obj j).basicOpen (f l) = ⊤ := by
  have hcpt : CompactSpace c.pt := Scheme.compactSpace_of_isLimit D c hc
  have : c.pt.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion jVY
  have haff : ∀ l, IsAffineOpen (c.pt.basicOpen (jVY.appTop (g l))) := fun l ↦ by
    rw [← Scheme.preimage_basicOpen_top,
      ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion jVY,
      show jVY ''ᵁ (jVY ⁻¹ᵁ Y.basicOpen (g l)) = Y.basicOpen (g l) from
        Opens.ext (Set.image_preimage_eq_of_subset fun x hx ↦ hin l hx)]
    exact (isAffineOpen_top Y).basicOpen (g l)
  have hcov : ⨆ l, c.pt.basicOpen (jVY.appTop (g l)) = ⊤ := by
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hcover ⟨x, rfl⟩)
    exact ⟨l, (Scheme.preimage_basicOpen_top jVY (g l)).le hl⟩
  exact exists_stage_affine_basicOpen_cover D c hc (fun l ↦ jVY.appTop (g l)) haff hcov

/-- The spectrum of a ring of finite type over the integers is locally of finite type over the
terminal scheme. -/
lemma locallyOfFiniteType_terminal_from_spec_of_finiteType (A : Type u) [CommRing A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] :
    LocallyOfFiniteType (terminal.from (Spec (CommRingCat.of A))) := by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  set φ : ULift.{u} ℤ →+* A :=
    (algebraMap ℤ A).comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom with hφ
  have hfac : terminal.from (Spec (CommRingCat.of A)) =
      Spec.map (CommRingCat.ofHom φ) ≫
        terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))) := terminal.hom_ext _ _
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).surjective)
  rw [hfac]
  infer_instance

end AlgebraicGeometry
