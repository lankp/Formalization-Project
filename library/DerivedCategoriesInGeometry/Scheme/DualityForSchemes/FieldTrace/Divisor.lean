/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Divisor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
public import SchemeTheory.Divisors.Ramification.Defs
public import SchemeTheory.Divisors.Ramification.GenericFibre
public import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Existence
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Neighbourhood
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Transport
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
import SchemeTheory.Divisors.GenericFunctions.CodimensionOne
import SchemeTheory.Divisors.Ramification.Basic
import SchemeTheory.Divisors.Ramification.Different
import SchemeTheory.Schemes.Modules.StalkSpecialization.Neighbourhood

/-!
# The canonical divisor of a finite cover

Let `g : V ⟶ W` be a maximally dominating finite morphism of normal schemes,
`W` integral, excellent and over `ℚ` with the dualizing complex $\omega$.

## Main results

* `AlgebraicGeometry.divisor_apply_of_isFieldTraceSection`: the coefficients of the canonical
  divisor of `V` for the rational section $\operatorname{Tr}_{L/K} \otimes s$ of $g^!\omega$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (3).
-/

public section

open CategoryTheory TopologicalSpace DCAG.ModuleSkyscraper Order
open DCAG.Duality AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open DCAG.Duality.FiniteTrace

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V]
  [IsNormal V] {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj)
  (s : RationalSection ω.obj) (g : V ⟶ W) [IsFinite g]
  (hg : IsMaximallyDominating g)

/-- The generic point of `W`, among the generic points. -/
local notation "η₀" =>
  (Subtype.mk (genericPoint W) (genericPoint_mem_genericPoints W) : genericPoints W)

omit [IsIntegral W] [IsNormal W] [IsNormal V] in
/-- If $H^m(E)$ is free over `U` with generator $a_0$, then a section `n` of $H^m(g^!E)$ over
$g^{-1}U$ gives the linear form `l` with $l(c)a_0 = \operatorname{Tr}(cn)$. -/
theorem exists_linearMap_app_smul_eq (E : quasiCoherentDerivedCategory W) {m : ℤ} {U : W.Opens}
    {a₀ : Γ(cohomologySheaf E.obj m, U)}
    (ha₀ : Function.Bijective fun b : Γ(W, U) ↦ b • a₀)
    (n : Γ(cohomologySheaf ((properShriek g).obj E).obj m, g ⁻¹ᵁ U)) :
    letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    ∃ l : Γ(V, g ⁻¹ᵁ U) →ₗ[Γ(W, U)] Γ(W, U),
      ∀ c, l c • a₀ = (cohomologyTrace g E m).app U (c • n) := by
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  choose l hl using fun c : Γ(V, g ⁻¹ᵁ U) ↦ ha₀.2 ((cohomologyTrace g E m).app U (c • n))
  refine ⟨{ toFun := l, map_add' c d := ha₀.1 ?_, map_smul' b c := ha₀.1 ?_ }, hl⟩
  · beta_reduce
    refine (hl _).trans (((congrArg _ (add_smul c d n)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) (hl c) (hl d)).symm.trans (add_smul _ _ _).symm))
  · beta_reduce
    refine (hl _).trans (((congrArg _ (mul_smul (g.app U b) c n)).trans ?_).trans
      ((congrArg (b • ·) (hl c)).symm.trans (smul_smul b (l c) a₀)))
    exact Scheme.Modules.Hom.app_smul (cohomologyTrace g E m) b (c • n)

include hω in
omit [IsIntegral W] [IsNormal W] [IsNormal V] in
/-- Let `n` generate the stalk of $H^m(g^!\omega)$ at `x`.  The linear form given by `n` generates
the linear forms on the functions on $g^{-1}U$ near `x`. -/
theorem exists_forall_eq_mul_of_span_germ_eq_top {m : ℤ} {U : W.Opens} (hU : IsAffineOpen U)
    [((restrictU U).obj ω).obj.IsGE m] {a₀ : Γ(cohomologySheaf ω.obj m, U)}
    (ha₀ : Function.Bijective fun b : Γ(W, U) ↦ b • a₀) {x : V} (hx : x ∈ g ⁻¹ᵁ U)
    {n : Γ(cohomologySheaf ((properShriek g).obj ω).obj m, g ⁻¹ᵁ U)}
    (hn : Submodule.span (M := (modulesStalkFunctor V x).obj
      (cohomologySheaf ((properShriek g).obj ω).obj m)) (V.presheaf.stalk x)
      {(cohomologySheaf ((properShriek g).obj ω).obj m).presheaf.germ _ x hx n} = ⊤) :
    letI : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
    ∀ l : Γ(V, g ⁻¹ᵁ U) →ₗ[Γ(W, U)] Γ(W, U),
      (∀ c, l c • a₀ = (cohomologyTrace g ω m).app U (c • n)) →
      ∀ f : Γ(V, g ⁻¹ᵁ U) →ₗ[Γ(W, U)] Γ(W, U),
        ∃ v ∉ ((hU.preimage g).primeIdealOf ⟨x, hx⟩).asIdeal, ∃ b, ∀ c, f (v * c) = l (b * c) := by
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  intro l hl f
  let N := cohomologySheaf ((properShriek g).obj ω).obj m
  have hN : N.IsCoherent :=
    isCoherent_homology_of_isDualizingComplex (isDualizingComplex_properShriek g ω hω) m
  obtain ⟨v, hv, h⟩ := exists_forall_smul_eq_smul (F := N) (hU.preimage g) hx n hn
  obtain ⟨n', hn'⟩ := exists_cohomologyTrace_smul_eq g U ω m
    (isBoundedBelow_of_isDualizingComplex _ hω) hU ((LinearMap.toSpanSingleton _ _ a₀).comp f)
  obtain ⟨b, hb⟩ := h n'
  refine ⟨v, hv, b, fun c ↦ ha₀.1 ?_⟩
  refine (hn' (v * c)).symm.trans (Eq.trans (congrArg _ ?_) (hl (b * c)).symm)
  rw [mul_comm v, mul_comm b, mul_smul, mul_smul, hb]

include hω in
/-- Two families of generic elements are equal if they have the same traces after multiplication
with the functions on $g^{-1}U$. -/
theorem eq_of_forall_genericTrace_preimageGerms_smul_eq {U : W.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (hη : genericPoint W ∈ U)
    {t t' : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj
      (cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀))}
    (h : ∀ c, genericTrace g hg _ (preimageGerms g hg U c • t) =
      genericTrace g hg _ (preimageGerms g hg U c • t')) : t = t' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_genericTrace_smul_eq_zero_of_isDualizingComplex
    hω s g hg fun L ↦ ?_)
  obtain ⟨d, hd, c, hc⟩ := exists_app_mul_eq_germ g hg hU L
  have hc' : preimageGerms g hg U c = (g.functionFieldPullback hg (W.presheaf.germ U _ hη d) :
      V.GenericFunctions) * L := by
    rw [← preimageGerms_app g hg hη]
    exact funext fun ζ ↦ (hc ζ).symm
  refine (smul_eq_zero_iff_right (germ_genericPoint_ne_zero hη hd)).1 ?_
  rw [← genericTrace_smul, smul_smul, ← hc', smul_sub, map_sub]
  exact sub_eq_zero.2 (h c)

include hω in
/-- Let `T` be the trace form of the family `t` with respect to $s = ka_0$, and `l` the linear form
of the section `n` with respect to $a_0$.  If $T(uc) = l(ec)$ for all `c`, then $ut = ken$. -/
theorem preimageGerms_smul_eq_of_trace {U : W.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (hη : genericPoint W ∈ U)
    {t : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj
      (cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀))}
    {T : V.GenericFunctions → W.functionField}
    (ht : ∀ L : V.GenericFunctions, genericTrace g hg _ (L • t) = T L • s.val η₀)
    {k : W.functionField} {a₀ : Γ(cohomologySheaf ω.obj (s.degree η₀), U)}
    (hs : k • ((cohomologySheaf ω.obj (s.degree η₀)).presheaf.germ U _ hη a₀ :
      (modulesStalkFunctor W (genericPoint W)).obj _) = s.val η₀)
    {n : Γ(cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀), g ⁻¹ᵁ U)}
    {l : Γ(V, g ⁻¹ᵁ U) → Γ(W, U)}
    (hl : ∀ c, l c • a₀ = (cohomologyTrace g ω (s.degree η₀)).app U (c • n))
    {u e : Γ(V, g ⁻¹ᵁ U)}
    (hu : ∀ c, T (preimageGerms g hg U (u * c)) = W.presheaf.germ U _ hη (l (e * c))) :
    preimageGerms g hg U u • t = ((g.functionFieldPullback hg k : V.GenericFunctions) *
      preimageGerms g hg U e) • fun ζ ↦ (cohomologySheaf ((properShriek g).obj ω).obj
        (s.degree η₀)).presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) n := by
  let N := cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀)
  let n' (ζ : genericPoints V) : (modulesStalkFunctor V ζ.1).obj N :=
    N.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) n
  let θ := preimageGerms g hg U
  have key (c : Γ(V, g ⁻¹ᵁ U)) : genericTrace g hg _ (θ c • (θ u • t)) =
      genericTrace g hg _ (θ c • (((g.functionFieldPullback hg k : V.GenericFunctions) * θ e) •
        n')) := by
    have h1 : genericTrace g hg _ (θ (e * c) • n') = W.presheaf.germ U _ hη (l (e * c)) •
        ((cohomologySheaf ω.obj (s.degree η₀)).presheaf.germ U _ hη a₀ :
          (modulesStalkFunctor W (genericPoint W)).obj _) :=
      (congrArg _ (funext fun ζ ↦ (germ_smul N _ (e * c) n).symm)).trans
        ((genericTrace_germ g hg hη ((e * c) • n)).trans ((congrArg _ (hl _).symm).trans
          (germ_smul _ hη _ a₀)))
    rw [smul_smul, ← map_mul, mul_comm c, ht, hu, ← hs, smul_smul, mul_left_comm, mul_smul,
      genericTrace_smul, ← map_mul, mul_comm c, h1]
    exact ((smul_smul _ _ _).trans (congrArg (· • _) (mul_comm _ _))).trans
      (smul_smul _ _ _).symm
  exact eq_of_forall_genericTrace_preimageGerms_smul_eq hω s g hg hU hη key

include hω in
/-- A rational section of `ω` is a rational function times a given generator over `U`, and the order
of this function at a prime divisor is the coefficient of the canonical divisor. -/
theorem exists_smul_germ_eq_val {U : W.Opens} (hU : IsAffineOpen U) (hη : genericPoint W ∈ U)
    {a₀ : Γ(cohomologySheaf ω.obj (s.degree η₀), U)}
    (ha₀ : Function.Bijective fun b : Γ(W, U) ↦ b • a₀) {w : W} (hw : coheight w = 1)
    (hwU : w ∈ U) :
    ∃ f : W.GenericFunctions, f η₀ ≠ 0 ∧ f η₀ • ((cohomologySheaf ω.obj (s.degree
      η₀)).presheaf.germ U _ hη a₀ : (modulesStalkFunctor W (genericPoint W)).obj _) = s.val η₀ ∧
        s.divisor hω w = W.orderAt f w := by
  let G := cohomologySheaf ω.obj (s.degree η₀)
  have hG : G.IsQuasicoherent := ω.2 _
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    ((span_germ_eq_top_of_bijective_smul G hU ha₀ hη).symm ▸ Submodule.mem_top (x := s.val η₀))
  have hk0 : k ≠ 0 := fun h ↦ s.ne_zero η₀ (hk.symm.trans
    ((congrArg (· • _) h).trans (zero_smul W.functionField _)))
  let f := W.genericFunctionsEquiv.symm k
  have hf : f η₀ = k := W.genericFunctionsEquiv.apply_symm_apply k
  have hηw : genericPoint W ⤳ w := (genericPoint_spec W).specializes (Set.mem_univ _)
  refine ⟨f, hf.trans_ne hk0, (congrArg (· • _) hf).trans hk, ?_⟩
  exact s.divisor_apply_eq_orderAt hω hw (η := η₀) hηw rfl
    (span_germ_eq_top_of_bijective_smul G hU ha₀ hwU) (hf.trans_ne hk0)
    (hk.symm.trans (congrArg₂ (· • ·) hf.symm
      (TopCat.Presheaf.germ_stalkSpecializes_apply G.presheaf hwU hηw a₀).symm))

/-- At a point of codimension one the cohomology sheaf of a dualizing complex in the degree of a
rational section is generated by a section over a given affine neighbourhood. -/
private theorem exists_section_span_germ_eq_top {E : quasiCoherentDerivedCategory V}
    (hE : IsDualizingComplex E.obj) (s' : RationalSection E.obj) {O : V.Opens}
    (hO : IsAffineOpen O) {x : V} (hx : coheight x = 1) (hxO : x ∈ O) {m : ℤ}
    (hm : s'.degree (V.componentGenericPoint x) = m) :
    ∃ n : Γ(cohomologySheaf E.obj m, O),
      Submodule.span (M := (modulesStalkFunctor V x).obj _) (V.presheaf.stalk x)
        {(cohomologySheaf E.obj m).presheaf.germ O x hxO n} = ⊤ := by
  subst hm
  have := E.2 (s'.degree (V.componentGenericPoint x))
  obtain ⟨γ, hγ⟩ := s'.exists_span_singleton_eq_top hE hx.le
  exact exists_span_germ_eq_top hO hxO _ hγ

omit [IsNormal W] [IsNoetherian W] [IsNoetherian V] [IsNormal V] [IsFinite g] in
/-- The pullback of a rational function which is not zero is not zero at any generic point. -/
private lemma genericPullback_apply_ne_zero {f : W.GenericFunctions}
    (hf : W.genericFunctionsEquiv f ≠ 0) (ζ : genericPoints V) : g.genericPullback hg f ζ ≠ 0 :=
  functionFieldPullback_genericFunctionsEquiv g hg f ▸
    (hf.isUnit.map ((Pi.evalRingHom (fun ζ : genericPoints V ↦ V.presheaf.stalk ζ.1) ζ).comp
      (g.functionFieldPullback hg).hom)).ne_zero

/-- The coefficients of the canonical divisor of `V` for the rational section
$s' = \operatorname{Tr}_{L/K} \otimes s$: at a prime divisor with generic point `x` and ramification
index `r` it is `r` times the coefficient of $K_W$ at `g x`, plus $r - 1$. -/
theorem divisor_apply_of_isFieldTraceSection (hW : IsExcellentOverRat W)
    {s' : RationalSection ((properShriek g).obj ω).obj} (hs' : IsFieldTraceSection g hg s s')
    {x : V} (hx : coheight x = 1) :
    s'.divisor (isDualizingComplex_properShriek g ω hω) x =
      g.ramificationIndex x * s.divisor hω (g x) + (g.ramificationIndex x - 1) := by
  have hgx : coheight (g x) = 1 := (coheight_apply_of_isFinite g hg x).trans hx
  obtain ⟨U, hU, hxU, hGE, a₀, ha₀⟩ := s.exists_isAffineOpen_isGE_bijective_smul hω hgx.le η₀
  have hη := ((genericPoint_spec W).specializes (Set.mem_univ (g x))).mem_open U.2 hxU
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  obtain ⟨hd, ht⟩ := hs'
  let ζ := V.componentGenericPoint x
  have hζ := V.componentGenericPoint_specializes x
  have hω' := isDualizingComplex_properShriek g ω hω
  obtain ⟨f, hf0, hf, hdiv⟩ := exists_smul_germ_eq_val hω s hU hη ha₀ hgx hxU
  let N := cohomologySheaf ((properShriek g).obj ω).obj (s.degree η₀)
  obtain ⟨n, hn⟩ := exists_section_span_germ_eq_top hω' s' (hU.preimage g) hx hxU (hd ζ)
  obtain ⟨l, hl⟩ := exists_linearMap_app_smul_eq g ω ha₀ n
  obtain ⟨u, hu, e, htr, he0, he⟩ := exists_forall_trace_preimageGerms_eq g hg hW hη hU hx hxU l
    (exists_forall_eq_mul_of_span_germ_eq_top hω g hU ha₀ hxU hn l hl)
  have h := congrFun (preimageGerms_smul_eq_of_trace hω s g hg hU hη
    ((isTraceFamily_iff g hg).1 ht) hf hl htr) ζ
  obtain ⟨v, hv⟩ := isUnit_germ (hU.preimage g) hxU hu
  have hpb := functionFieldPullback_genericFunctionsEquiv g hg f
  have hf0' := genericPullback_apply_ne_zero g hg hf0 ζ
  have hu' := (TopCat.Presheaf.germ_stalkSpecializes_apply V.presheaf hxU hζ u).symm.trans
    (congrArg _ hv.symm)
  have hs := eq_smul_specializationMap_of_smul_eq (N := N) hζ v hu'
    (h.trans (congrArg₂ (· • ·) (congrArg (· * _) (congrFun hpb ζ))
      (TopCat.Presheaf.germ_stalkSpecializes_apply N.presheaf hxU hζ n).symm))
  let : Field (V.presheaf.stalk ζ.1) := (isField_stalk_of_mem_genericPoints ζ.2).toField
  rw [s'.divisor_apply_eq_orderAt _ hx (η := ζ) hζ (hd ζ) (f := g.genericPullback hg f *
    preimageGerms g hg U e) ((Submodule.span_singleton_smul_eq v⁻¹.isUnit _).trans hn)
    (mul_ne_zero hf0' he0) hs, hdiv, orderAt_mul hf0' he0,
    orderAt_genericPullback_eq_ramificationIndex_mul g hg hx hgx, ← he]
  ring

end AlgebraicGeometry
