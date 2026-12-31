/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelComorphism
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# A morphism whose pullback of coherent sheaves is the identity

Let $X$ be a locally Noetherian scheme separated over $S$ whose closed points are dense in every
closed subset, for example a separated scheme locally of finite type over a field, and
$g \colon X \to X$ a morphism over $S$ which fixes the closed points.  If $g^*$ is isomorphic to
the identity functor on coherent sheaves, then $g$ is the identity.

At a closed point $x$, the naturality for the multiplication by $c \in \mathcal{O}_{X,x}$ on
$\mathcal{O}_{X,x}/\mathfrak{m}^t$ gives $g^\sharp(c) - c \in \mathfrak{m}^t$ for all $t$, and
Krull's intersection theorem gives $g^\sharp(c) = c$.  Hence the ideal sheaf of the equalizer of $g$
and the identity, a closed subscheme of $X$, is zero.

## Main results

* `AlgebraicGeometry.Scheme.eq_id_of_natIso_pullback`: such a morphism is the identity.

## References

* [Stacks, Tags 00IP, 01KM]
-/

public section

open CategoryTheory Limits DCAG.Duality TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (g : X ⟶ X)
  (θ : (coherentObjects X).ι ⋙ Modules.pullback g ≅ (coherentObjects X).ι)

omit [IsLocallyNoetherian X] in
/-- Every element of the stalk at the closed point $y$ of $\mathcal{O}_X/\mathfrak{m}_y^t$ is the
germ of a global section. -/
theorem exists_Γgerm_eq_pointTestModule {y : X} (hy : IsClosed ({y} : Set X)) {t : ℕ} (ht : t ≠ 0)
    (m : ToType (TopCat.Presheaf.stalk (pointTestModule y t).presheaf y)) :
    ∃ s : Γ(pointTestModule y t, ⊤), ((pointTestModule y t).presheaf.Γgerm y).hom s = m := by
  let I := IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
  have : Subsingleton (I ^ t).subscheme := by
    refine subsingleton_of_range_subsingleton (I ^ t).subschemeι ?_
    have h₁ : SheafOfModules.supp (pointTestModule y t) =
        Set.range (ConcreteCategory.hom (I ^ t).subschemeι.base) :=
      DCAG.Chow.supp_pushforwardStructureSheaf _
    rw [← h₁, supp_pointTestModule y hy ht]
    exact Set.subsingleton_singleton
  exact exists_Γgerm_eq_pushforward_unit (I ^ t).subschemeι
    (idealPowSubschemePoint I ht y (mem_support_vanishingIdeal_closure_singleton y)) m

omit [IsLocallyNoetherian X] in
/-- The property that a germ of a global section has its annihilator in $\mathfrak{m}^t$ transports
along an equality of points. -/
theorem forall_smul_Γgerm_eq_zero_congr_point (F : X.Modules) {y x : X} (hyx : y = x) {t : ℕ}
    (s : Γ(F, ⊤)) (h : ∀ c : X.presheaf.stalk y, c • (F.presheaf.Γgerm y).hom s = 0 →
      c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ t) (c : X.presheaf.stalk x)
    (hc : c • (F.presheaf.Γgerm x).hom s = 0) :
    c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ t := by
  subst hyx
  exact h c hc

include θ in
/-- At a closed point $x$ fixed by $g$, the comorphism of $g$ and the identity agree modulo every
power of the maximal ideal. -/
theorem stalkMap_germ_sub_germ_mem_pow_of_natIso {x : X} (hx : IsClosed ({x} : Set X))
    (hgx : g.base x = x) {t : ℕ} (ht : t ≠ 0) (V : X.Opens) (hyV : g.base x ∈ V) (hxV : x ∈ V)
    (r : Γ(X, V)) :
    (g.stalkMap x) ((X.presheaf.germ V (g.base x) hyV) r) - (X.presheaf.germ V x hxV) r ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ t := by
  have hy : IsClosed ({g.base x} : Set X) := by rwa [hgx]
  have hF : coherentObjects X (pointTestModule (g.base x) t) := isCoherent_pointTestModule _ t
  let e := pointTestModuleStalkEquiv (g.base x) hy ht
  obtain ⟨s, hs⟩ := exists_Γgerm_eq_pointTestModule hy ht (e.symm 1)
  obtain ⟨s', hs'⟩ := exists_Γgerm_eq_pointTestModule hy ht
    ((X.presheaf.germ V (g.base x) hyV) r •
      ((pointTestModule (g.base x) t).presheaf.Γgerm (g.base x)).hom s)
  have htr := Γgerm_smul_congr_point _ hgx V hyV hxV r s s' hs'
  have key := smul_eq_of_semilinear (g.stalkMap x).hom
    (kappaHom g θ x (pointTestModule (g.base x) t) hF)
    (natIsoUnitScalar g θ x) ((X.presheaf.germ V x hxV) r)
    ((X.presheaf.germ V (g.base x) hyV) r) _ _ _ _
    (kappaHom_Γgerm g θ x _ hF s) (kappaHom_Γgerm g θ x _ hF s') hs' htr
  have hann := forall_smul_Γgerm_eq_zero_congr_point (pointTestModule (g.base x) t) hgx s
    (t := t) fun c hc ↦ by
      rw [hs] at hc
      have h₁ := congrArg e hc
      rw [map_smul, e.apply_symm_apply, map_zero] at h₁
      exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [Algebra.smul_def] using h₁)
  refine (Ideal.unit_mul_mem_iff_mem _ (isUnit_natIsoUnitScalar g θ x)).1 (hann _ ?_)
  rw [mul_sub, sub_smul, mul_comm, sub_eq_zero]
  exact key

include θ in
/-- At a closed point $x$ fixed by $g$, the comorphism of $g$ is the identity, by Krull's
intersection theorem ([Stacks, Tag 00IP]). -/
theorem stalkMap_germ_eq_of_natIso {x : X} (hx : IsClosed ({x} : Set X)) (hgx : g.base x = x)
    (V : X.Opens) (hyV : g.base x ∈ V) (hxV : x ∈ V) (r : Γ(X, V)) :
    (g.stalkMap x) ((X.presheaf.germ V (g.base x) hyV) r) = (X.presheaf.germ V x hxV) r := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (Ideal.IsPrime.ne_top inferInstance)]
  refine (Submodule.mem_iInf _).2 fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact stalkMap_germ_sub_germ_mem_pow_of_natIso g θ hx hgx ht V hyV hxV r

include θ in
/-- At a closed point $x$ fixed by $g$, the morphisms $g$ and $\operatorname{id}_X$ agree on
$\operatorname{Spec}(\mathcal{O}_{X,x})$. -/
theorem fromSpecStalk_comp_eq_of_natIso {x : X} (hx : IsClosed ({x} : Set X))
    (hgx : g.base x = x) : X.fromSpecStalk x ≫ g = X.fromSpecStalk x := by
  have h : g.stalkMap x = X.presheaf.stalkSpecializes (specializes_of_eq hgx.symm) := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
    ext r
    refine (stalkMap_germ_eq_of_natIso g θ hx hgx V hV (hgx ▸ hV) r).trans ?_
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ hV
      (specializes_of_eq hgx.symm) r).symm
  rw [← SpecMap_stalkMap_fromSpecStalk, h]
  exact SpecMap_stalkSpecializes_fromSpecStalk _

omit [IsLocallyNoetherian X] in
/-- A section whose germs at the closed points vanish is zero. -/
theorem eq_zero_of_forall_germ_eq_zero [JacobsonSpace X] {U : X.Opens} (r : Γ(X, U))
    (h : ∀ x (hxU : x ∈ U), IsClosed ({x} : Set X) → X.presheaf.germ U x hxU r = 0) : r = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun w hw ↦ ?_
  have hw' : w ∈ U := hw
  obtain ⟨x, ⟨hwx, hxU⟩, hx⟩ := nonempty_inter_closedPoints (Z := closure {w} ∩ (U : Set X))
    ⟨w, subset_closure rfl, hw'⟩ (isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed)
  have hs : w ⤳ x := specializes_iff_mem_closure.2 hwx
  have e := TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hxU hs r
  rw [h x hxU hx, map_zero] at e
  exact e.symm.trans (map_zero (X.presheaf.germ U w hw').hom).symm

omit [IsLocallyNoetherian X] in
/-- A closed immersion through which $\operatorname{Spec}(\mathcal{O}_{X,x}) \to X$ factors for
every closed point $x$ is an isomorphism: the stalks of its ideal sheaf at the closed points are
zero. -/
theorem isIso_of_forall_fromSpecStalk_factors [JacobsonSpace X] {W : Scheme.{u}} (ι : W ⟶ X)
    [IsClosedImmersion ι] (h : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ l : Spec (X.presheaf.stalk x) ⟶ W, l ≫ ι = X.fromSpecStalk x) : IsIso ι := by
  refine IsClosedImmersion.isIso_iff_ker_eq_bot.2 (le_bot_iff.1 fun U r hr ↦ ?_)
  rw [Hom.ker_apply, RingHom.mem_ker] at hr
  refine eq_zero_of_forall_germ_eq_zero r fun x hxU hx ↦ ?_
  obtain ⟨l, hl⟩ := h x hx
  have h₁ : (X.fromSpecStalk x).app U r = 0 := by
    rw [← hl, Hom.comp_app]
    exact (congrArg (l.app _) hr).trans (map_zero _)
  have hU : X.fromSpecStalk x ⁻¹ᵁ U.1 = ⊤ :=
    (IsLocalRing.closedPoint_mem_iff _).1 (show X.fromSpecStalk x _ ∈ U.1 from
      (fromSpecStalk_closedPoint (X := X) (x := x)).symm ▸ hxU)
  have : IsIso (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U.1 ≤ ⊤)) := ⟨homOfLE hU.ge, rfl, rfl⟩
  rw [fromSpecStalk_app hxU] at h₁
  exact (ConcreteCategory.bijective_of_isIso ((ΓSpecIso (X.presheaf.stalk x)).inv ≫
    (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE le_top).op)).1 (h₁.trans (map_zero _).symm)

include θ in
/-- Let $X$ be separated over $S$ and $g$ a morphism over $S$ which fixes the closed points.  If
$g^*$ is isomorphic to the identity functor on coherent sheaves, then $g$ is the identity: the
equalizer of $g$ and $\operatorname{id}_X$ is a closed subscheme ([Stacks, Tag 01KM]), and its ideal
sheaf is zero. -/
theorem eq_id_of_natIso_pullback [JacobsonSpace X] {S : Scheme.{u}} (b : X ⟶ S) [IsSeparated b]
    (hb : g ≫ b = b) (hg : ∀ x, IsClosed ({x} : Set X) → g.base x = x) : g = 𝟙 X := by
  let g' : Over.mk b ⟶ Over.mk b := Over.homMk g hb
  have : IsSeparated (Over.mk b).hom := ‹_›
  let ι : _ ⟶ X := (equalizer.ι g' (𝟙 _)).left
  have : IsIso ι := isIso_of_forall_fromSpecStalk_factors ι fun x hx ↦ by
    let j : Over.mk (X.fromSpecStalk x ≫ b) ⟶ Over.mk b := Over.homMk (X.fromSpecStalk x)
    refine ⟨(equalizer.lift j ?_).left, congrArg Over.Hom.left (equalizer.lift_ι j _)⟩
    ext1
    exact (fromSpecStalk_comp_eq_of_natIso g θ hx (hg x hx)).trans (Category.comp_id _).symm
  rw [← cancel_epi ι]
  exact congrArg Over.Hom.left (equalizer.condition g' (𝟙 _))

end AlgebraicGeometry.Scheme
