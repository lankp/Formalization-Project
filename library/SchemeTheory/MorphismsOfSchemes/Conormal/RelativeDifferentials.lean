/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Assembly/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.DiagonalHy.Basic
public import SchemeTheory.MorphismsOfSchemes.DiagonalCotangentTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Affine
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative differentials are the conormal sheaf of the diagonal

For a morphism of schemes `f : X ⟶ S` with diagonal `Δ`, the sheaf of relative differentials
`Ω_{X/S}` is isomorphic to the conormal sheaf of `Δ`, and `d b` corresponds to the class of `p₂^♯ b
- p₁^♯ b`.

## Main definitions

* `DCAG.DifferentialsDiagonalConormal.relativeDifferentialsIsoDiagonalConormal`: the isomorphism.

## Main results

* `DCAG.DifferentialsDiagonalConormal.isIso_toConormal`: the canonical morphism `Ω_{X/S} ⟶ 𝒞_Δ` is
  an isomorphism.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction TensorProduct

universe u

namespace DCAG.DifferentialsDiagonalConormal

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)

/-- The function `p₁^♯ b` on `p₁⁻¹U ⊓ p₂⁻¹U`. -/
noncomputable abbrev projOne (b : Γ(X, U)) :
    Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) :=
  ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
    (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b

/-- The function `p₂^♯ b` on `p₁⁻¹U ⊓ p₂⁻¹U`. -/
noncomputable abbrev projTwo (b : Γ(X, U)) :
    Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) :=
  ((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
    (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b

/-- The restriction of `p₁^♯ b` to the diagonal is `b`. -/
theorem diagAppLE_projOne (b : Γ(X, U)) :
    ((DCAG.DiagonalChart.diagAppLE f U).hom) (projOne f U b) = b :=
  congr($(DCAG.DiagonalChart.fst_appLE_comp_diagAppLE f U) b)

/-! ### Restriction along an equality of opens -/

section Transport

/-- The restriction of a function from an open to itself is the function. -/
theorem presheaf_map_self {Y : Scheme.{u}} {a : Y.Opens} (g : a ⟶ a) (t : Γ(Y, a)) :
    (Y.presheaf.map g.op).hom t = t := by
  rw [Subsingleton.elim g (𝟙 a)]
  simp

/-- The restriction of a module along an equality of opens is bijective. -/
theorem bijective_map_eqToHom {Y : Scheme.{u}} (M : Y.Modules) {a b : Y.Opens} (h : a = b) :
    Function.Bijective (fun z : M.val.obj (.op b) ↦ ((M.val.map (eqToHom h).op).hom z)) := by
  have key : ∀ {a b : Y.Opens} (h : a = b) (z : M.val.obj (.op b)),
      ((M.val.map (eqToHom h.symm).op).hom ((M.val.map (eqToHom h).op).hom z)) = z := fun h z ↦
    (DCAG.ConormalLocality.map_map M (eqToHom h.symm) (eqToHom h) z).trans
      (DCAG.ConormalLocality.map_self M _ z)
  exact Function.bijective_iff_has_inverse.2
    ⟨fun w ↦ ((M.val.map (eqToHom h.symm).op).hom w), key h, key h.symm⟩

/-- For `W = i⁻¹V`, the function `i^♯ c` on `W` is `i^♯ c` on `i⁻¹V`. -/
theorem map_appLE_eq_app {Z Y : Scheme.{u}} (i : Z ⟶ Y) (V : Y.Opens) {W : Z.Opens}
    (hW : i ⁻¹ᵁ V = W) (c : Γ(Y, V)) :
    (Z.presheaf.map (eqToHom hW).op).hom ((i.appLE V W hW.ge).hom c) =
      (i.app V).hom c := by
  subst hW
  rw [Scheme.Hom.appLE_eq_app]
  exact presheaf_map_self _ _

end Transport

/-! ### Sections over a preimage as sections of the direct image -/

section PushSection

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y) (M : SheafOfModules.{u} Z.ringCatSheaf) (V : Y.Opens)
  {W : Z.Opens} (hW : i ⁻¹ᵁ V = W)

/-- For `W = i⁻¹V`, a section of `ℳ` over `W` as a section over `i⁻¹V`. -/
noncomputable abbrev srcSection (z : M.val.obj (.op W)) : M.val.obj (.op (i ⁻¹ᵁ V)) :=
  ((M.val.map (eqToHom hW).op).hom z)

/-- The product of a scalar with a section of a presheaf of modules. -/
noncomputable abbrev psmul {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {O : Cᵒᵖ} (r : R.obj O) (z : M.obj O) : M.obj O := r • z

/-- For `W = i⁻¹V`, a section of `ℳ` over `W` as a section of `i_* ℳ` over `V`. -/
noncomputable abbrev pushSection (z : M.val.obj (.op W)) :
    ((modulePushforward i.toLRSHom.toShHom).obj M).val.obj (.op V) :=
  ((M.val.map (eqToHom hW).op).hom z)

/-- For a linear map `φ` on the sections of `i_* ℳ` over `V` and a function `c` on `V`, `φ (i^♯ c ·
z) = c · φ z`. -/
theorem pushSection_smul {N : ModuleCat.{u} ↑(DCAG.LeibnizDerivation.xRing V)}
    (φ : ((modulePushforward i.toLRSHom.toShHom).obj M).val.obj (.op V) ⟶ N)
    (c : Γ(Y, V)) (z : M.val.obj (.op W)) :
    φ.hom (pushSection i M V hW
        (psmul M.val (DCAG.LeibnizDerivation.toXRing ((i.appLE V W hW.ge).hom c)) z)) =
      DCAG.LeibnizDerivation.toXRing c • φ.hom (pushSection i M V hW z) := by
  refine Eq.trans ?_ (map_smul φ.hom (DCAG.LeibnizDerivation.toXRing c)
    (pushSection i M V hW z))
  refine congrArg (fun t ↦ φ.hom t) ?_
  refine Eq.trans (PresheafOfModules.map_smul _ _
    (DCAG.LeibnizDerivation.toXRing ((i.appLE V W hW.ge).hom c)) z) ?_
  exact congrArg (fun r ↦ psmul M.val r (srcSection i M V hW z))
    (map_appLE_eq_app i V hW c)

end PushSection

/-! ### The class of `p₂^♯ b - p₁^♯ b` in `I / I²` -/

/-- The class of `p₂^♯ b - p₁^♯ b` over `U`, as a section over the preimage of `ambientChart f U`,
is the image of `deltaIdealSection f U b`. -/
theorem srcSection_cls (b : Γ(X, U)) :
    srcSection (pullback.diagonal f) (DCAG.Conormal.conormalSheaf (pullback.diagonal f))
        (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)
        (DCAG.LeibnizDerivation.cls f U b) =
      ((DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.map
          (eqToHom (DCAG.ConormalPullback.preimage_eq_liftCoborder_preimage
            (pullback.diagonal f) (DCAG.LeibnizDerivation.ambientChart f U))).op).hom
        (DCAG.LeibnizDerivation.quotientApp f
          ((pullback.diagonal f).coborderRange.ι ⁻¹ᵁ
            DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.deltaIdealSection f U b)) := by
  refine Eq.trans (DCAG.ConormalLocality.map_map _
    (eqToHom (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U))
    (homOfLE (DCAG.LeibnizDerivation.le_chart_preimage f U)) _) ?_
  exact PresheafOfModules.congr_map_apply
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val
    (congrArg Quiver.Hom.op (Subsingleton.elim _ _)) _

/-- Let `U` be affine over an affine open `V` of `S`, and `I` the kernel of `diagAppLE f U`. The
sections of `Δ_* 𝒞_Δ` over `ambientChart f U` are in linear bijection with `I / I²`, and the class
of `p₂^♯ b - p₁^♯ b` corresponds to that of the function. -/
theorem exists_conormalComparison {V : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    ∃ Ψ : ((modulePushforward (pullback.diagonal f).toLRSHom.toShHom).obj
          (DCAG.Conormal.conormalSheaf (pullback.diagonal f))).val.obj
          (.op (DCAG.LeibnizDerivation.ambientChart f U)) ⟶
        ModuleCat.of Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U)
          (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom).Cotangent,
      Function.Bijective Ψ.hom ∧
        ∀ b : Γ(X, U),
          Ψ.hom (pushSection (pullback.diagonal f)
              (DCAG.Conormal.conormalSheaf (pullback.diagonal f))
              (DCAG.LeibnizDerivation.ambientChart f U)
              (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)
              (DCAG.LeibnizDerivation.cls f U b)) =
            (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom).toCotangent
              ⟨projTwo f U b - projOne f U b,
                DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE f U b⟩ := by
  obtain ⟨e, he⟩ := DCAG.DiagonalPresentation.exists_diagonalPresentation_ker f U hV hU hUV
  refine ⟨(DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent
      (pullback.diagonal f) (DCAG.LeibnizDerivation.ambientChart f U)
      (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV) _ e he).hom,
    ConcreteCategory.bijective_of_isIso _, fun b ↦ ?_⟩
  refine Eq.trans ?_ (DCAG.ConormalPullback.conormalAffineSectionsIsoCotangent_toCotangent
    (pullback.diagonal f) (DCAG.LeibnizDerivation.ambientChart f U)
    (DCAG.LeibnizDerivation.isAffineOpen_ambientChart f U hV hU hUV) _ e he
    ⟨projTwo f U b - projOne f U b, DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE f U b⟩
    (DCAG.LeibnizDerivation.deltaIdealSection f U b)
    ((DCAG.DiagonalConormalKernel.appLE_coborderRange_delta f U b).trans
      (DCAG.LeibnizDerivation.ι_deltaIdealSection f U b).symm))
  exact congrArg _ (srcSection_cls f U b)

/-! ### Kähler differentials and `I / I²` -/

/-- The isomorphism `cotangentEquiv` satisfies `e (t · ω) = t · e ω`, where `t` acts on the target
through `A ⟶ B`. -/
theorem cotangentEquiv_smul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hbij : Function.Bijective (algebraMap A B)) (J : Ideal A) (I : Ideal B)
    (hJI : Ideal.comap (algebraMap A B) I = J) (h : J ≤ Ideal.comap (algebraMap A B) I)
    (t : A) (ω : J.Cotangent) :
    DCAG.DiagonalCotangentTransport.cotangentEquiv hbij J I hJI h (t • ω) =
      (algebraMap A B t) •
        DCAG.DiagonalCotangentTransport.cotangentEquiv hbij J I hJI h ω := by
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul B t _).symm

/-- Let `φ : A ⊗[R] A ⟶ B` be a bijective ring map and `I` an ideal of `B` whose preimage is the
kernel of the multiplication. There is an additive bijection `Ω[A⁄R] ⟶ I / I²` that takes `a · ω`
to `φ (a ⊗ 1)` times the image of `ω`, and `d b` to the class of `φ (1 ⊗ b - b ⊗ 1)`. -/
private theorem exists_kaehlerDifferential_addHom_cotangent {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] (φ : A ⊗[R] A →+* B) (hφ : Function.Bijective φ)
    (I : Ideal B) (hI : I.comap φ = KaehlerDifferential.ideal R A) :
    ∃ g : Ω[A⁄R] →+ I.Cotangent, Function.Bijective g ∧
      (∀ (a : A) (ω : Ω[A⁄R]), g (a • ω) = φ (a ⊗ₜ 1) • g ω) ∧
        ∀ (b : A) (hb : φ (1 ⊗ₜ b - b ⊗ₜ 1) ∈ I),
          g (KaehlerDifferential.D R A b) = I.toCotangent ⟨_, hb⟩ := by
  let _ : Algebra (A ⊗[R] A) B := φ.toAlgebra
  let e := DCAG.DiagonalCotangentTransport.cotangentEquiv hφ
    (KaehlerDifferential.ideal R A) I hI hI.ge
  refine ⟨e.toLinearMap.toAddMonoidHom, e.bijective, fun a ω ↦ ?_, fun b hb ↦ ?_⟩
  · exact (congrArg e (IsScalarTower.algebraMap_smul (A ⊗[R] A) a ω).symm).trans
      (cotangentEquiv_smul hφ _ _ hI hI.ge (algebraMap A (A ⊗[R] A) a) ω)
  · exact (congrArg e (DCAG.DiagonalConormal.toCotangent_one_tmul_sub_tmul_one R A b).symm).trans
      (DCAG.DiagonalCotangentTransport.cotangentEquiv_toCotangent hφ _ _ hI hI.ge _
        (DCAG.DiagonalConormal.one_tmul_sub_tmul_one_mem_ker R A b) hb)

/-- Let `U` be affine over an affine open `V` of `S`, and `I` the kernel of `diagAppLE f U`. There
is an additive bijection `Ω[Γ(X, U)⁄Γ(S, V)] ⟶ I / I²` that takes `a · ω` to `p₁^♯ a` times the
image of `ω`, and `d b` to the class of `p₂^♯ b - p₁^♯ b`. -/
@[sga "6 VIII 2.2", sga "7 VI 5.5" "(V), special case"]
theorem exists_kaehlerComparison {V : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) [Algebra Γ(S, V) Γ(X, U)]
    (halg : CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U)) = f.appLE V U hUV) :
    ∃ g : Ω[Γ(X, U)⁄Γ(S, V)] →+
        (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom).Cotangent,
      Function.Bijective g ∧
        (∀ (a : Γ(X, U)) (ω : Ω[Γ(X, U)⁄Γ(S, V)]), g (a • ω) = projOne f U a • g ω) ∧
          ∀ b : Γ(X, U), g (KaehlerDifferential.D Γ(S, V) Γ(X, U) b) =
            (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom).toCotangent
              ⟨projTwo f U b - projOne f U b,
                DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE f U b⟩ := by
  obtain ⟨g, hg, hs, hD⟩ := exists_kaehlerDifferential_addHom_cotangent
    (DCAG.DiagonalChart.tensorIsoChart f V U hUV halg hV hU).hom.hom
    (ConcreteCategory.bijective_of_isIso
      (DCAG.DiagonalChart.tensorIsoChart f V U hUV halg hV hU).hom)
    (RingHom.ker (DCAG.DiagonalChart.diagAppLE f U).hom)
    (DCAG.DiagonalChart.kaehlerIdeal_eq_comap_ker_diagAppLE f V U hUV halg hV hU).symm
  refine ⟨g, hg, fun a ω ↦ (hs a ω).trans (congrArg (fun r ↦ r • g ω)
    (congr($(DCAG.DiagonalChart.includeLeft_tensorIsoChart f V U hUV halg hV hU) a))), fun b ↦ ?_⟩
  have h := DCAG.DiagonalChart.tensorIsoChart_one_tmul_sub_tmul_one f V U hUV halg hV hU b
  exact (hD b (h.symm ▸ DCAG.DiagonalConormalKernel.delta_mem_ker_diagAppLE f U b)).trans
    (congrArg _ (Subtype.ext h))

section Spanning

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {N : Type u} [AddCommGroup N]

/-- Let `k : Ω[A⁄R] ⟶ M` be linear, `β : M ⟶ N` and `g : Ω[A⁄R] ⟶ N` additive bijections, and
suppose that both change `a ·` into the same map of `N`. If `β (k (d b)) = g (d b)` for all `b`,
then `k` is bijective. -/
theorem bijective_of_spanning {M : ModuleCat.{u} A} (k : Ω[A⁄R] →ₗ[A] M) (β : M → N)
    (g : Ω[A⁄R] →+ N)
    (sc : A → N → N) (hβ0 : β 0 = 0) (hβadd : ∀ x y : M, β (x + y) = β x + β y)
    (hβ : Function.Bijective β) (hg : Function.Bijective g)
    (hβs : ∀ (a : A) (z : M), β (a • z) = sc a (β z))
    (hgs : ∀ (a : A) (ω : Ω[A⁄R]), g (a • ω) = sc a (g ω))
    (hgen : ∀ b : A, β (k (KaehlerDifferential.D R A b)) = g (KaehlerDifferential.D R A b)) :
    Function.Bijective k := by
  have key : ∀ ω : Ω[A⁄R], β (k ω) = g ω := by
    intro ω
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hmem using Submodule.span_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact hgen b
    | zero => rw [map_zero, hβ0, map_zero]
    | add x y _ _ hx hy => rw [map_add, hβadd, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hβs, hx, hgs]
  refine ⟨fun x y hxy ↦ hg.1 ?_, fun m ↦ ?_⟩
  · exact (key x).symm.trans (by rw [hxy]; exact key y)
  · obtain ⟨ω, hω⟩ := hg.2 (β m)
    exact ⟨ω, hβ.1 ((key ω).trans hω)⟩

end Spanning

/-! ### The isomorphism -/

/-- For a linear map `φ` on the sections of `Δ_* 𝒞_Δ` over `ambientChart f U` and a function `a` on
`U`, `φ (a · z) = p₁^♯ a · φ z`. -/
private theorem pushSection_diagonal_smul
    {N : ModuleCat.{u} ↑(DCAG.LeibnizDerivation.xRing (DCAG.LeibnizDerivation.ambientChart f U))}
    (φ : ((modulePushforward (pullback.diagonal f).toLRSHom.toShHom).obj
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f))).val.obj
        (.op (DCAG.LeibnizDerivation.ambientChart f U)) ⟶ N) (a : Γ(X, U))
    (z : (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val.obj (.op U)) :
    φ.hom (pushSection (pullback.diagonal f) _ _
        (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)
        (psmul (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val
          (DCAG.LeibnizDerivation.toXRing a) z)) =
      DCAG.LeibnizDerivation.toXRing (projOne f U a) • φ.hom (pushSection (pullback.diagonal f)
        _ _ (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U) z) := by
  refine Eq.trans ?_ (pushSection_smul (pullback.diagonal f) _ _
    (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U) φ (projOne f U a) z)
  exact congrArg (fun r ↦ φ.hom (pushSection (pullback.diagonal f) _ _
    (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)
    (psmul (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val
      (DCAG.LeibnizDerivation.toXRing r) z))) (diagAppLE_projOne f U a).symm

/-- For an affine open `U` of `X` over an affine open `V` of `S`, the map `kaehlerToConormal f V U
hUV` is an isomorphism. -/
@[ega "IV 17.13.5" "special case", sga "6 VIII 2.2", sga "7 VI 5.5" "(V), special case"]
theorem isIso_kaehlerToConormal {V : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    IsIso (DCAG.LeibnizDerivation.kaehlerToConormal f V U hUV) := by
  let _inst : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  obtain ⟨Ψ, hΨbij, hΨgen⟩ := exists_conormalComparison f U hV hU hUV
  obtain ⟨g, hgbij, hgs, hggen⟩ := exists_kaehlerComparison f U hV hU hUV rfl
  refine (ConcreteCategory.isIso_iff_bijective
    (DCAG.LeibnizDerivation.kaehlerToConormal f V U hUV)).2 ?_
  refine bijective_of_spanning (DCAG.LeibnizDerivation.kaehlerToConormal f V U hUV).hom
    (fun z ↦ Ψ.hom (pushSection (pullback.diagonal f)
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f))
      (DCAG.LeibnizDerivation.ambientChart f U)
      (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U) z))
    g (fun a w ↦ projOne f U a • w) ?_ (fun x y ↦ ?_)
    (hΨbij.comp (bijective_map_eqToHom (DCAG.Conormal.conormalSheaf (pullback.diagonal f))
      (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U)))
    hgbij (fun a z ↦ ?_) hgs (fun b ↦ ?_)
  · exact (congrArg Ψ.hom (map_zero _)).trans (map_zero _)
  · exact (congrArg Ψ.hom (map_add _ _ _)).trans (map_add _ _ _)
  · exact pushSection_diagonal_smul f U Ψ a z
  · refine Eq.trans (congrArg (fun t ↦ Ψ.hom (pushSection (pullback.diagonal f)
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f))
      (DCAG.LeibnizDerivation.ambientChart f U)
      (DCAG.LeibnizDerivation.diagonal_preimage_ambientChart f U) t))
      (DCAG.LeibnizDerivation.kaehlerToConormal_d f V U hUV b)) ?_
    exact (hΨgen b).trans (hggen b).symm

/-- The canonical morphism `Ω_{X/S} ⟶ 𝒞_Δ` is an isomorphism ([Stacks, Tag 08S2]). -/
instance isIso_toConormal : IsIso (DCAG.LeibnizDerivation.toConormal f) :=
  DCAG.LeibnizDerivation.isIso_toConormal_of_forall_isIso_kaehlerToConormal f
    fun _V U hUV hV hU ↦ isIso_kaehlerToConormal f U hV hU hUV

section Card

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The isomorphism of the relative differentials `Ω_{X/S}` with the conormal sheaf of the diagonal
`X ⟶ X ×_S X` ([Stacks, Tag 08S2]). -/
@[stacks 08S2,
  ega "IV 16.3.1" "Ω¹_{X/S}=Gr₁(Δ_f)",
  sga "7 VI 5.5" "ordinary schemes",
  ega "IV 17.13.5"]
noncomputable def relativeDifferentialsIsoDiagonalConormal :
    Scheme.Hom.relativeDifferentials f ≅
      DCAG.Conormal.conormalSheaf (pullback.diagonal f) :=
  DCAG.LeibnizDerivation.diagonalConormalIso f

end Card

end DCAG.DifferentialsDiagonalConormal
