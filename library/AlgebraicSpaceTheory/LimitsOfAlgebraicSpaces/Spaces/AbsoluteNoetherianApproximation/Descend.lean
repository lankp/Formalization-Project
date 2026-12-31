/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AbsoluteNoetherianApproximation/Descend.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library; the proofs divided into lemmas.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiltrationElementarySquares
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemConvention
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SchemeStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SiteConventionAlgebraicLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SiteConventionCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Absolute Noetherian approximation: descent of an étale scheme

Let `U = lim U_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces of
finite type over `Spec ℤ` with affine transition morphisms that satisfies
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`, and let `W` be a quasi-compact and
quasi-separated scheme étale over `U`. Then there are a stage `U_0` and an étale morphism
`W_0 ⟶ U_0` of finite presentation such that `W` is the limit of the `W_0 ×_{U_0} U_i`, and these
are schemes.

## Main results

* `AlgebraicGeometry.Space.exists_etaleSchemeSystem_of_isLimit`: the descent of `W ⟶ U` in the proof
  of [Stacks Project, Tag 07SU]. An étale quasi-compact and quasi-separated scheme `W` over the
  limit `U = lim U_i` is the limit of a system of quasi-compact schemes `W_i`, for `i` at or beyond
  some index, étale over `U_i` and locally of finite type over `Spec ℤ`, with cartesian transition
  squares, affine transition morphisms and `W = W_i ×_{U_i} U`.
* `AlgebraicGeometry.Space.exists_etaleSchemeSystem_of_stages`: let `E` be an inverse system of
  presheaves over the tail of the index set above `k`, with a natural transformation to the
  restriction of the system `D` whose naturality squares are cartesian. Let its members be
  representable, quasi-compact and étale over the stages, and its limit the presheaf of `W`,
  compatibly with `W ⟶ Y`. Then `E` is given by a system of quasi-compact schemes, étale over the
  stages and locally of finite type over `Spec ℤ`, with affine transition morphisms and limit `W`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}}

/-! ### From a cartesian system of representable presheaves to a system of schemes -/

/-- A system of representable presheaves is represented by a system of objects, and a cone over it
with representable vertex by a cone over that system. -/
private theorem exists_natIso_comp_yoneda {C : Type*} [Category.{u} C] {J : Type*} [Category* J]
    (E : J ⥤ Cᵒᵖ ⥤ Type u) (hE : ∀ j, (E.obj j).IsRepresentable) {W : C}
    (c : (Functor.const J).obj (yoneda.obj W) ⟶ E) :
    ∃ (Ws : J ⥤ C) (α : Ws ⋙ yoneda ≅ E) (π : (Functor.const J).obj W ⟶ Ws),
      ∀ j, yoneda.map (π.app j) = c.app j ≫ α.inv.app j := by
  have hE' j : yoneda.essImage (E.obj j) := ⟨(E.obj j).reprX, ⟨(E.obj j).reprW⟩⟩
  let α := Functor.essImage.liftFunctorCompIso E yoneda hE'
  refine ⟨_, α, { app := fun j ↦ yoneda.preimage (c.app j ≫ α.inv.app j)
                  naturality := fun j j' e ↦ yoneda.map_injective ?_ },
    fun j ↦ yoneda.map_preimage _⟩
  have h₁ := c.naturality e
  have h₂ := α.inv.naturality e
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp] at h₁
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Functor.map_comp, Category.id_comp,
    Functor.map_preimage]
  rw [h₁, Category.assoc, h₂, Category.assoc, Functor.comp_map]

/-- A morphism of schemes in the site is affine if it is affine as a morphism of algebraic
spaces. -/
theorem isAffineHom_toScheme_map_of_isAffineHom_yoneda_map {S : Scheme.{u}} {hS : B.Contains S}
    {U V : BigFppfOver B S hS} (f : U ⟶ V) (hf : IsAffineHom B S hS (yoneda.map f)) :
    _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map f) := by
  have h := ((isAffineHom_tfae_of_isAlgebraicSpace B S hS (yoneda.map f)
    (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS _)).out 2 1).mp hf
  exact (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ f).mp h.2

/-- Let `E` be an inverse system of presheaves over the tail of the index set above `k`, with a
natural transformation to the restriction of the system `D` whose naturality squares are cartesian.
Let its members be representable, quasi-compact and étale over the stages, and its limit the
presheaf of `W`, compatibly with `W ⟶ Y`. Then `E` is given by a system of quasi-compact schemes,
étale over the stages and locally of finite type over `Spec ℤ`, with affine transition morphisms and
limit `W`. -/
theorem exists_etaleSchemeSystem_of_stages
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hAff : ∀ {j j' : Iᵒᵖ} (e : j ⟶ j'),
      IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (D.map e))
    (hDft : ∀ j, IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))))
    {Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (uπ : (Functor.const Iᵒᵖ).obj Y ⟶ D)
    (W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) (gW : yoneda.obj W ⟶ Y) (k : I)
    (E : (LimitTail I k)ᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
    (p : E ⟶ (Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D)
    (hpb : ∀ {j j' : (LimitTail I k)ᵒᵖ} (e : j ⟶ j'), IsPullback (E.map e) (p.app j)
      (p.app j') (((Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D).map e))
    (hrep : ∀ j, (E.obj j).IsRepresentable)
    (hEqc : ∀ j, IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal (E.obj j))
    (hEet : ∀ j, IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (p.app j))
    (c : (Functor.const (LimitTail I k)ᵒᵖ).obj (yoneda.obj W) ⟶ E)
    (hc : IsLimit (Cone.mk _ c))
    (hcomp : ∀ j, c.app j ≫ p.app j = gW ≫ uπ.app (op j.unop.1))
    (hcart : ∀ j, IsPullback (c.app j) gW (p.app j) (uπ.app (op j.unop.1))) :
    ∃ (Ws : (LimitTail I k)ᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
      (g : Ws ⋙ yoneda ⟶ (Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D)
      (wπ : (Functor.const (LimitTail I k)ᵒᵖ).obj W ⟶ Ws),
      (∀ j, IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (g.app j)) ∧
      (∀ {j j' : (LimitTail I k)ᵒᵖ} (e : j ⟶ j'), IsPullback (yoneda.map (Ws.map e))
        (g.app j) (g.app j') (((Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D).map e)) ∧
      (∀ j, CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
        (Ws.obj j))) ∧
      (∀ j, LocallyOfFiniteType
        (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
          (Ws.obj j)))) ∧
      (∀ {j j' : (LimitTail I k)ᵒᵖ} (e : j ⟶ j'), _root_.AlgebraicGeometry.IsAffineHom
        ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (Ws.map e))) ∧
      (∀ j, yoneda.map (wπ.app j) ≫ g.app j = gW ≫ uπ.app (op j.unop.1)) ∧
      (∀ j, IsPullback (yoneda.map (wπ.app j)) gW (g.app j) (uπ.app (op j.unop.1))) ∧
      Nonempty (IsLimit ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone
        (Cone.mk W wπ))) := by
  obtain ⟨Ws, α, wπ, hyw⟩ := exists_natIso_comp_yoneda E hrep c
  let g : Ws ⋙ yoneda ⟶ (Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D := α.hom ≫ p
  have het j : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (g.app j) :=
    isEtale_comp B (⊤_ Scheme.{u}) B.contains_terminal
      (isEtale_of_iso B (⊤_ Scheme.{u}) B.contains_terminal (α.app j)) (hEet j)
  have hsq {j j' : (LimitTail I k)ᵒᵖ} (e : j ⟶ j') : IsPullback (yoneda.map (Ws.map e))
      (g.app j) (g.app j') (((Subtype.mono_coe fun i ↦ k ≤ i).functor.op ⋙ D).map e) :=
    (hpb e).of_iso (α.app j).symm (α.app j').symm (Iso.refl _) (Iso.refl _) (α.inv.naturality e)
      (by simp [g]) (by simp [g]) (by simp)
  have hAffSch {j j' : (LimitTail I k)ᵒᵖ} (e : j ⟶ j') : _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (Ws.map e)) :=
    isAffineHom_toScheme_map_of_isAffineHom_yoneda_map _
      (IsAffineHom.of_isPullback (hsq e).flip (hAff _))
  have hinit (j : (LimitTail I k)ᵒᵖ) :
      (Over.post (X := j) (Subtype.mono_coe fun i ↦ k ≤ i).functor.op).Initial :=
    initial_post_limitTailForget k j
  have hlimY : IsLimit (yoneda.mapCone (Cone.mk W wπ)) :=
    ((IsLimit.postcomposeInvEquiv α _).symm hc).ofIsoLimit
      (Cone.ext (Iso.refl _) (fun j ↦ by simp [hyw]))
  refine ⟨Ws, g, wπ, het, hsq, fun j ↦ ?_, fun j ↦ ?_, hAffSch, fun j ↦ ?_, fun j ↦ ?_,
    ⟨isLimitMapConeToSchemeOfIsLimitMapConeYoneda Ws hAffSch
      (SiteContainsBaseChangeLimits.of_isPullback _ g hsq hAff hconv) _ hlimY⟩⟩
  · exact compactSpace_of_isQuasiCompactSpace_yoneda_obj B (⊤_ Scheme.{u}) B.contains_terminal
      (isQuasiCompactSpace_of_iso B (⊤_ Scheme.{u}) B.contains_terminal (α.app j).symm (hEqc j))
  · exact GluedEtaleQuotient.locallyOfFiniteType_of_etale (hDft _) (g.app j)
      ((isEtale_iff_presheaf_of_yoneda B (⊤_ Scheme.{u}) B.contains_terminal (g.app j)).mp (het j))
  · rw [hyw]
    simp [g, hcomp]
  · exact (hcart j).of_iso (Iso.refl _) (α.app j).symm (Iso.refl _) (Iso.refl _) (by simp [hyw])
      (by simp) (by simp [g]) (by simp)

/-! ### The stages of the descent -/

section Stages

variable {I : Type u} [Preorder I]
  (D : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)

variable [IsDirected I (· ≤ ·)]

/-- Let `W ⟶ Y` be a morphism to the limit of the `U_i`, and let `W₀ ⟶ U_{i₀}` be a morphism whose
base change to `Y` is `W`. Then `W` is the limit of the `W₀ ×_{U_{i₀}} U_i` for `i ≥ k`, and is the
base
change of each of them. -/
theorem exists_isLimit_baseChangeOverSystem
    {Y Z Z₀ : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (uπ : (Functor.const Iᵒᵖ).obj Y ⟶ D) (huπ : IsLimit (Cone.mk Y uπ)) (gW : Z ⟶ Y)
    {i₀ k : I} (hk : i₀ ≤ k) (h₀ : Z₀ ⟶ D.obj (op i₀)) {a : Z ⟶ Z₀}
    (hsq : IsPullback a gW h₀ (uπ.app (op i₀))) :
    ∃ c : (Functor.const (LimitTail I k)ᵒᵖ).obj Z ⟶
        baseChangeOverSystem B (⊤_ Scheme.{u}) B.contains_terminal _ (limitTailToStage D hk) h₀,
      Nonempty (IsLimit (Cone.mk Z c)) ∧
      ∀ j, IsPullback (c.app j) gW
        ((baseChangeOverProj B (⊤_ Scheme.{u}) B.contains_terminal _ (limitTailToStage D hk) h₀).app
          j)
        (uπ.app (op j.unop.1)) := by
  have _ : ((Subtype.mono_coe fun i ↦ k ≤ i).functor).Final := by
    refine (Monotone.final_functor_iff (Subtype.mono_coe fun i ↦ k ≤ i)).2 fun l ↦ ?_
    obtain ⟨m, h₀, hl⟩ := exists_ge_ge k l
    exact ⟨⟨m, h₀⟩, hl⟩
  let C := (Cone.mk Y uπ).whisker (Subtype.mono_coe fun i ↦ k ≤ i).functor.op
  have hC : IsLimit C := (Functor.Initial.isLimitWhiskerEquiv _ _).symm huπ
  have hg : ∀ j, C.π.app j ≫ (limitTailToStage D hk).app j = uπ.app (op i₀) := fun j ↦
    (uπ.naturality (homOfLE (hk.trans j.unop.2)).op).symm.trans (Category.id_comp _)
  let bc := baseChangeOverCone B (⊤_ Scheme.{u}) B.contains_terminal _ (limitTailToStage D hk) h₀ C
    (uπ.app (op i₀))
    hg
  refine ⟨(bc.extend hsq.flip.isoPullback.hom).π,
    ⟨(isLimitBaseChangeOverCone B (⊤_ Scheme.{u}) B.contains_terminal _ _ h₀ _ _ hg hC).ofIsoLimit
      (Cone.extendIso bc hsq.flip.isoPullback.symm)⟩, fun j ↦ ?_⟩
  refine (isPullback_baseChangeOverMap B (⊤_ Scheme.{u}) B.contains_terminal (uπ.app (op i₀))
    ((limitTailToStage D hk).app j) (C.π.app j) (hg j) h₀).of_iso hsq.flip.isoPullback.symm
      (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans
      (Iso.inv_hom_id_assoc hsq.flip.isoPullback (bc.π.app j)).symm
  · simp
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (hD : ∀ j, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
  (hAff : ∀ {j j' : Iᵒᵖ} (e : j ⟶ j'), IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (D.map e))
  (hDqc : ∀ j, IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
  (hDqs : ∀ j, IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))

/-- An étale morphism from a quasi-compact and quasi-separated scheme to a limit of algebraic spaces
is the base change of a morphism of finite presentation to one of the stages. -/
private theorem exists_isFinitePresentation_isPullback_of_isEtale_of_isAbsolutelyQuasiSeparated
    {B : BigFppfSite}
    {I : Type u} [Preorder I]
    {D : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    [IsDirected I fun (x1 x2 : I) ↦ x1 ≤ x2]
    (hD : ∀ (j : Iᵒᵖ), IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    (hAff : ∀ {j j' : Iᵒᵖ} (e : j ⟶ j'),
      IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (D.map e))
    (hDqc : ∀ (j : Iᵒᵖ), IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    (hDqs : ∀ (j : Iᵒᵖ),
      IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    [Nonempty I]
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hlim : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (limit D))
    {W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    [CompactSpace ↥((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)]
    {g : yoneda.obj W ⟶ limit D} (hg : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal g)
    (hlimqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (limit D))
    (hW : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (yoneda.obj W))
    (hWqs' : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (yoneda.obj W)) :
    ∃ (i₀ : I) (Z₀ : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
      (h₀ : Z₀ ⟶ D.obj (op i₀)) (a : yoneda.obj W ⟶ Z₀),
      IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Z₀ ∧
        IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal h₀ ∧
          IsPullback a g h₀ (limit.π D (op i₀)) := by
  obtain ⟨⟨i₀⟩, Y₀, hY₀, hY₀fp, ⟨φ⟩⟩ :=
    exists_model_of_finitePresentation_of_siteContainsBaseChangeLimits B
      (⊤_ Scheme.{u}) B.contains_terminal
      D hD hAff hDqc hDqs hconv hlim (Over.mk g) hW
      ⟨isLocallyOfFinitePresentation_of_isEtale B (⊤_ Scheme.{u}) B.contains_terminal hg,
        isQuasiCompact_of_isQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal hlim hlimqs
          (isQuasiCompact_yoneda_of_compact B (⊤_ Scheme.{u}) B.contains_terminal W inferInstance)
            _,
        isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B
          (⊤_ Scheme.{u}) B.contains_terminal hW hWqs' _⟩
  refine ⟨i₀, Y₀.left, Y₀.hom, φ.hom.left ≫ pullback.fst Y₀.hom (limit.π D (op i₀)), hY₀, hY₀fp,
    (IsPullback.of_hasPullback Y₀.hom (limit.π D (op i₀))).of_iso
      ((Over.forget _).mapIso φ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · simp
  · have := Over.w φ.inv
    simp only [Over.mk_hom, Over.pullback_obj_hom] at this
    simp [this]
  · simp
  · simp

include hD hAff hDqc hDqs in
/-- A quasi-compact and quasi-separated scheme `W` étale over the limit of the `U_i` is the base
change of an algebraic space of finite presentation over some `U_{i₀}`. -/
theorem exists_isFinitePresentation_isPullback_of_isEtale [Nonempty I]
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hlim : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (limit D))
    (W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
    [CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)]
    [hWqs : QuasiSeparatedSpace
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)]
    (g : yoneda.obj W ⟶ limit D) (hg : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal g) :
    ∃ (i₀ : I) (Z₀ : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
      (h₀ : Z₀ ⟶ D.obj (op i₀))
      (a : yoneda.obj W ⟶ Z₀), IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Z₀ ∧
        IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal h₀ ∧
        IsPullback a g h₀ (limit.π D (op i₀)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hlimqs : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (limit D) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal hlim
      (hDqs (op i))
      (isQuasiSeparated_of_isAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (limit.π D (op i)) hlim
        (hD _)
        (isAffineHom_limitπ_of_siteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D
          hconv hAff _))
  have hW := isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) B.contains_terminal W
  have hWqs' : IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (yoneda.obj W) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B (⊤_ Scheme.{u}) B.contains_terminal _
      ⟨W, hWqs, ⟨Functor.RepresentableBy.yoneda W⟩⟩
  exact exists_isFinitePresentation_isPullback_of_isEtale_of_isAbsolutelyQuasiSeparated hD hAff
      hDqc hDqs hconv hlim hg
      hlimqs hW hWqs'

variable (hlim : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (limit D))
  {i₀ : I} {Z₀ : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
  (h₀ : Z₀ ⟶ D.obj (op i₀))
  (hZ₀ : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal Z₀)
  (hfp : IsFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal h₀)

/-- A morphism `W₀ ⟶ U_{i₀}` of finite presentation, regarded as a morphism of algebraic spaces over
`U_{i₀}` whose base changes to the `U_i` and to their limit are studied. -/
noncomputable def descentSituationOfStage :
    MorphismDescentSituation B (⊤_ Scheme.{u}) B.contains_terminal I where
  base := D
  base_isAlgebraicSpace _ := hD _
  transition_affine := hAff
  limit_isAlgebraicSpace := hlim
  initial := i₀
  source₀ := Z₀
  target₀ := D.obj (op i₀)
  sourceToBase := h₀
  targetToBase := 𝟙 _
  map₀ := h₀
  map₀_over := Category.comp_id _
  source₀_isAlgebraicSpace := hZ₀
  target₀_isAlgebraicSpace := hD _
  base₀_quasiCompact := hDqc _
  base₀_quasiSeparated := hDqs _
  source₀_quasiCompact :=
    isQuasiCompactSpace_source_of_isQuasiCompact B (⊤_ Scheme.{u}) B.contains_terminal (hD _)
      (hDqc _) hfp.2.1
  source₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isFinitePresentation B (⊤_ Scheme.{u}) B.contains_terminal hZ₀
      (hDqs _) hfp
  target₀_quasiCompact := hDqc _
  target₀_quasiSeparated := hDqs _

include hD hAff hDqc hDqs hlim hZ₀ hfp in
/-- If the base change of `W₀ ⟶ U_{i₀}` to the limit is étale, then so is its base change to `U_j`
for all `j` at or beyond some index. -/
theorem exists_forall_isEtale_pullback_fst_of_isEtale_limit
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hEt : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (pullback.fst (limit.π D (op i₀)) h₀)) :
    ∃ (k : I) (hk : i₀ ≤ k), ∀ (j : I) (hj : k ≤ j),
      IsEtale B (⊤_ Scheme.{u}) B.contains_terminal
        (pullback.fst (D.map (homOfLE (hk.trans hj)).op) h₀) := by
  let M := descentSituationOfStage D hD hAff hDqc hDqs hlim h₀ hZ₀ hfp
  have hiso {A : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (q : A ⟶ D.obj (op i₀)) :
      IsIso (pullback.fst q (𝟙 (D.obj (op i₀)))) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have hid {A : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (q : A ⟶ D.obj (op i₀)) :
      IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (pullback.fst q (𝟙 (D.obj (op i₀)))) :=
    have := hiso q
    isEtale_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
      (asIso (pullback.fst q (𝟙 (D.obj (op i₀)))))
  have hEtLim : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal M.mapLimit := by
    have _ : IsIso (pullback.fst (limit.π M.base (op M.initial)) M.targetToBase) := hiso _
    rw [(IsIso.eq_comp_inv
      (pullback.fst (limit.π M.base (op M.initial)) M.targetToBase)).2 M.mapLimit_fst]
    exact isEtale_comp B (⊤_ Scheme.{u}) B.contains_terminal hEt
      (isEtale_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
      (asIso (inv (pullback.fst (limit.π M.base (op M.initial)) M.targetToBase))))
  obtain ⟨k, hk, hEtk⟩ :=
    M.exists_isEtale_mapAt_of_siteContainsBaseChangeLimits hconv hEtLim hfp.1
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have hfst : M.mapAt j (hk.trans hj) ≫ pullback.fst (D.map (homOfLE (hk.trans hj)).op) (𝟙 _) =
      pullback.fst (D.map (homOfLE (hk.trans hj)).op) h₀ := M.mapAt_fst j (hk.trans hj)
  exact (congrArg (IsEtale B (⊤_ Scheme.{u}) B.contains_terminal ·) hfst).mp
    (isEtale_comp B (⊤_ Scheme.{u}) B.contains_terminal (M.isEtale_mapAt_of_le hk hj hEtk)
      (hid _))

include hD hAff hDqc hDqs hlim hZ₀ hfp in
/-- If the base change of `W₀ ⟶ U_{i₀}` to the limit is a scheme, then so is its base change to
`U_j` for all `j` at or beyond some index. -/
theorem exists_forall_isRepresentable_pullback_of_isRepresentable_limit
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hrep : (pullback (limit.π D (op i₀)) h₀).IsRepresentable) :
    ∃ (k : I) (hk : i₀ ≤ k), ∀ (j : I) (hj : k ≤ j),
      (pullback (D.map (homOfLE (hk.trans hj)).op) h₀).IsRepresentable := by
  let M := descentSituationOfStage D hD hAff hDqc hDqs hlim h₀ hZ₀ hfp
  obtain ⟨⟨k, hk⟩, hrepk⟩ := (M.stagesBaseChangeDescentSituation h₀ hZ₀ M.source₀_quasiCompact
    M.source₀_quasiSeparated).exists_isRepresentable_system_obj_of_siteContainsBaseChangeLimits
      (M.siteContainsBaseChangeLimits_stagesBaseChangeSystem hconv h₀) hrep
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have _ : (pullback (D.map (homOfLE hk).op) h₀).IsRepresentable := hrepk
  have hcomm : D.map (homOfLE hj).op ≫ D.map (homOfLE hk).op =
      D.map (homOfLE (hk.trans hj)).op := (D.map_comp _ _).symm
  exact isRepresentable_of_isAffineHom B (⊤_ Scheme.{u}) B.contains_terminal
    (baseChangeOverMap B (⊤_ Scheme.{u}) B.contains_terminal _ _ _ hcomm h₀)
    (isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) B.contains_terminal _ _ (hD _) hZ₀ (hD _))
    (isAlgebraicSpace_pullback B (⊤_ Scheme.{u}) B.contains_terminal _ _ (hD _) hZ₀ (hD _))
    (IsAffineHom.of_isPullback
      (isPullback_baseChangeOverMap B (⊤_ Scheme.{u}) B.contains_terminal _ _ _
      hcomm h₀).flip (hAff _))

end Stages

/-! ### The descent of an étale scheme over the limit -/

/-- The descent of `W ⟶ U` in the proof of [Stacks Project, Tag 07SU]. An étale quasi-compact and
quasi-separated scheme `W` over the limit `U = lim U_i` is the limit of a system of quasi-compact
schemes `W_i`, for `i` at or beyond some index, étale over `U_i` and locally of finite type over
`Spec ℤ`, with cartesian transition squares, affine transition morphisms and `W = W_i ×_{U_i} U`. -/
theorem exists_etaleSchemeSystem_of_isLimit
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)
    (hconv : SiteContainsBaseChangeLimits B (⊤_ Scheme.{u}) B.contains_terminal D)
    (hD : ∀ j, IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    (hAff : ∀ {j j' : Iᵒᵖ} (e : j ⟶ j'),
      IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (D.map e))
    (hDqc : ∀ j, IsQuasiCompactSpace B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    (hDqs : ∀ j, IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))
    (hDft : ∀ j, IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal (D.obj j))))
    {Y : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (uπ : (Functor.const Iᵒᵖ).obj Y ⟶ D) (huπ : IsLimit (Cone.mk Y uπ))
    (W : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
    (hWc : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W))
    (hWqs : QuasiSeparatedSpace
      ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W))
    (gW : yoneda.obj W ⟶ Y) (hgW : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal gW) :
    ∃ (i₀ : I) (Ws : (LimitTail I i₀)ᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
      (g : Ws ⋙ yoneda ⟶ (Subtype.mono_coe fun i ↦ i₀ ≤ i).functor.op ⋙ D)
      (wπ : (Functor.const (LimitTail I i₀)ᵒᵖ).obj W ⟶ Ws),
      (∀ j, IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (g.app j)) ∧
      (∀ {j j' : (LimitTail I i₀)ᵒᵖ} (e : j ⟶ j'), IsPullback (yoneda.map (Ws.map e))
        (g.app j) (g.app j') (((Subtype.mono_coe fun i ↦ i₀ ≤ i).functor.op ⋙ D).map e)) ∧
      (∀ j, CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
        (Ws.obj j))) ∧
      (∀ j, LocallyOfFiniteType
        (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
          (Ws.obj j)))) ∧
      (∀ {j j' : (LimitTail I i₀)ᵒᵖ} (e : j ⟶ j'), _root_.AlgebraicGeometry.IsAffineHom
        ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (Ws.map e))) ∧
      (∀ j, yoneda.map (wπ.app j) ≫ g.app j = gW ≫ uπ.app (op j.unop.1)) ∧
      (∀ j, IsPullback (yoneda.map (wπ.app j)) gW (g.app j) (uπ.app (op j.unop.1))) ∧
      Nonempty (IsLimit ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).mapCone
        (Cone.mk W wπ))) := by
  have hlim := isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits B (⊤_ Scheme.{u})
    B.contains_terminal D hconv hD hAff hDqc
  let e : Y ≅ limit D := huπ.conePointUniqueUpToIso (limit.isLimit D)
  have he j : e.hom ≫ limit.π D j = uπ.app j := huπ.conePointUniqueUpToIso_hom_comp _ j
  have hEt := isEtale_comp B (⊤_ Scheme.{u}) B.contains_terminal hgW
    (isEtale_of_iso B (⊤_ Scheme.{u}) B.contains_terminal e)
  obtain ⟨i₀, Z₀, h₀, a, hZ₀, hfp, hsq⟩ := exists_isFinitePresentation_isPullback_of_isEtale D hD
    hAff hDqc hDqs hconv hlim W (gW ≫ e.hom) hEt
  have hfst : IsEtale B (⊤_ Scheme.{u}) B.contains_terminal (pullback.fst (limit.π D (op i₀)) h₀) :=
    hsq.flip.isoPullback_inv_fst ▸ isEtale_comp B (⊤_ Scheme.{u}) B.contains_terminal
      (isEtale_of_iso B (⊤_ Scheme.{u}) B.contains_terminal hsq.flip.isoPullback.symm) hEt
  obtain ⟨k₁, hk₁, hEt₁⟩ := exists_forall_isEtale_pullback_fst_of_isEtale_limit D hD hAff hDqc
    hDqs hlim h₀ hZ₀ hfp hconv hfst
  obtain ⟨k₂, hk₂, hrep₂⟩ := exists_forall_isRepresentable_pullback_of_isRepresentable_limit D hD
    hAff hDqc hDqs hlim h₀ hZ₀ hfp hconv
    (isRepresentable_of_natIso (yoneda.obj W) hsq.flip.isoPullback)
  obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) k₁ k₂
  let t := limitTailToStage D (hk₁.trans h₁k)
  obtain ⟨c, ⟨hc⟩, hcart⟩ := exists_isLimit_baseChangeOverSystem D uπ huπ gW (hk₁.trans h₁k) h₀
    (hsq.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp) (by simp) (by simp [← he]))
  exact ⟨k, exists_etaleSchemeSystem_of_stages D hconv hAff hDft uπ W gW k _
    (baseChangeOverProj B (⊤_ Scheme.{u}) B.contains_terminal _ t h₀)
    (fun {j j'} f ↦ isPullback_baseChangeOverMap B (⊤_ Scheme.{u}) B.contains_terminal (t.app j)
      (t.app j') _ ((t.naturality f).trans (Category.comp_id _)) h₀)
    (fun j ↦ hrep₂ _ (h₂k.trans j.unop.2))
    (fun j ↦ isQuasiCompactSpace_pullback B (⊤_ Scheme.{u}) B.contains_terminal (t.app j) h₀ (hD _)
      (hD _) (hDqc _) (isQuasiCompactSpace_source_of_isQuasiCompact B (⊤_ Scheme.{u})
        B.contains_terminal (hD _) (hDqc _) hfp.2.1) (hDqs _))
    (fun j ↦ hEt₁ _ (h₁k.trans j.unop.2)) c hc (fun j ↦ (hcart j).w) hcart⟩

end AlgebraicGeometry.Space

end
