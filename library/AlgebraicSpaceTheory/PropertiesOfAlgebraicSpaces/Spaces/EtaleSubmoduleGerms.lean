/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSubmoduleGerms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmoduleGluing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionFiber

/-!
# Germs of submodules along étale morphisms

Let `g : Y ⟶ X` be an étale morphism of algebraic spaces, let `M` be an `𝒪_X`-module and let `N` be
a submodule of `M|_Y`. For a geometric point `x̄` of `X` and a lift `t` of `x̄` to `Y` this file
considers the germs in `M_x̄` of the sections of `N` at `t`. The stalk of `M|_Y` at `t` is `M_x̄`
(`AlgebraicGeometry.Space.restrictionPresheafFiberIso`), so these germs determine `N`, and they do
not change when `N` is restricted along an étale morphism to `Y`. This gives a criterion for the
compatibility of submodules on different étale charts.

## Main definitions

* `AlgebraicGeometry.Space.etaleGermSet`: the set of germs.

## Main results

* `AlgebraicGeometry.Space.mem_of_forall_germ_mem_etaleGermSet`: a section lies in `N` if its germs
  do.
* `AlgebraicGeometry.Space.etaleGermSet_along`: the invariance under étale restriction.
* `AlgebraicGeometry.Space.map_mem_of_etaleGermSet_subset`: the criterion for compatibility.

## References

* [Stacks Project, Tag 08GT](https://stacks.math.columbia.edu/tag/08GT)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presheaf of sets on the small étale site that underlies an `𝒪_X`-module. -/
abbrev etaleModuleSectionsPresheaf {X : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u :=
  M.val.presheaf ⋙ forget AddCommGrpCat.{u}

/-- A section `s` of `M` over a chart `V` lies in a submodule `N` if every lift to `V` of a
geometric point has a neighbourhood on which the restriction of `s` lies in `N`. -/
theorem mem_of_forall_germ_mem {X : AlgebraicSpaces B S hS} {M : Modules.{u, u} B S hS X.1 X.2}
    (N : M.Submodule) (V : SmallEtale B S hS X.1) (s : M.val.obj (op V))
    (h : ∀ (y : GeometricPoint B S hS X.1) (p : (etaleSitePoint B S hS X.1 y X.2).fiber.obj V),
      ∃ (V' : SmallEtale B S hS X.1) (ψ : V' ⟶ V)
        (p' : (etaleSitePoint B S hS X.1 y X.2).fiber.obj V'),
        (etaleSitePoint B S hS X.1 y X.2).fiber.map ψ p' = p ∧
          M.val.map ψ.op s ∈ N.obj (op V')) :
    s ∈ N.obj (op V) := by
  refine N.isSheaf (X := op V) s ?_
  refine smallEtale_sieve_of_pointwise_covering B S hS X.1 V _ fun z ↦ ?_
  obtain ⟨y, p, z', hz'⟩ := exists_geo_lift_at_chart_point B S hS X.1 V z
  obtain ⟨V', ψ, p', hp', hmem⟩ := h y p
  refine ⟨V', ψ, hmem, (BigFppfOver.toScheme B S hS).map p'.1 z', ?_⟩
  have e := Functor.map_comp (BigFppfOver.toScheme B S hS) p'.1
    ((SmallEtale.toOver B S hS X.1).map ψ)
  rw [← hz', ← hp']
  exact (congrArg (fun k ↦ k z') e).symm

section GermSet

variable {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
  {M : Modules.{u, u} B S hS X.1 X.2}

/-- The set of germs at `x̄` of the sections of `N ⊆ M|_Y` over the charts of `Y`, at the lifts of a
lift `t` of `x̄` to `Y`. -/
def etaleGermSet (N : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule)
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x) :
    Set ((etaleSitePoint B S hS X.1 x X.2).presheafFiber.obj
      (etaleModuleSectionsPresheaf B S hS M)) :=
  {e | ∃ (V : SmallEtale B S hS Y.1) (w : (liftSitePoint B S hS g t).fiber.obj V)
    (n : M.val.obj (op ((smallEtalePostcomp B S hS g hg).obj V))),
      n ∈ N.obj (op V) ∧
        (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber ((smallEtalePostcomp B S hS g hg).obj V)
          (pushLift B S hS g hg V t w) (etaleModuleSectionsPresheaf B S hS M) n = e}

/-- The germ of a section of `N` lies in `etaleGermSet`. -/
theorem germ_mem_etaleGermSet (N : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule)
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x)
    (V : SmallEtale B S hS Y.1) (w : (liftSitePoint B S hS g t).fiber.obj V)
    (n : M.val.obj (op ((smallEtalePostcomp B S hS g hg).obj V))) (hn : n ∈ N.obj (op V)) :
    (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber ((smallEtalePostcomp B S hS g hg).obj V)
      (pushLift B S hS g hg V t w) (etaleModuleSectionsPresheaf B S hS M) n ∈
        etaleGermSet B S hS g hg N t :=
  ⟨V, w, n, hn, rfl⟩

/-- The value on a germ of the isomorphism between the stalk of the restriction of a presheaf of
sets to `Y` at a lift of `x̄` and its stalk at `x̄`. -/
theorem restrictionPresheafFiberIso_hom_toPresheafFiber_apply
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x)
    (P : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (Z : SmallEtale B S hS Y.1)
    (z : (liftSitePoint B S hS g t).fiber.obj Z)
    (a : P.obj (op ((smallEtalePostcomp B S hS g hg).obj Z))) :
    ((restrictionPresheafFiberIso (A := Type u) B S hS g hg t).app P).hom
        ((liftSitePoint B S hS g t).toPresheafFiber Z z
          ((smallEtalePostcomp B S hS g hg).op ⋙ P) a) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber
        ((smallEtalePostcomp B S hS g hg).obj Z) (pushLift B S hS g hg Z t z) P a := by
  have := ConcreteCategory.congr_hom
    (restrictionPresheafFiberIso_toPresheafFiber (A := Type u) B S hS g hg t P Z z) a
  rwa [ConcreteCategory.comp_apply] at this

/-- Let `Q ⟶ P` be a morphism of presheaves of sets on the small étale site of `X` and let `t` be a
lift of `x̄` to `Y`. The image in `P_x̄` of a germ of `Q` at `x̄` is that of a germ of a section
over a chart of `Y` at a lift of `t`. -/
private theorem exists_toPresheafFiber_pushLift_eq
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x)
    {Q P : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u} (ι : Q ⟶ P) (V : SmallEtale B S hS X.1)
    (w : (etaleSitePoint B S hS X.1 x X.2).fiber.obj V) (q : Q.obj (op V)) :
    ∃ (V' : SmallEtale B S hS Y.1) (w' : (liftSitePoint B S hS g t).fiber.obj V')
      (m : Q.obj (op ((smallEtalePostcomp B S hS g hg).obj V'))),
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber ((smallEtalePostcomp B S hS g hg).obj V')
        (pushLift B S hS g hg V' t w') P (ι.app _ m) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber V w P (ι.app _ q) := by
  let ιg := (restrictionPresheafFiberIso (A := Type u) B S hS g hg t).app Q
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso ιg.hom).2
    ((etaleSitePoint B S hS X.1 x X.2).toPresheafFiber V w Q q)
  obtain ⟨V', w', m, rfl⟩ := (liftSitePoint B S hS g t).toPresheafFiber_jointly_surjective
    (P := (smallEtalePostcomp B S hS g hg).op ⋙ Q) r
  have h1 := restrictionPresheafFiberIso_hom_toPresheafFiber_apply B S hS g hg t Q V' w' m
  have h2 := congrArg ((etaleSitePoint B S hS X.1 x X.2).presheafFiber.map ι) (h1.symm.trans hr)
  have hn1 := (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber_naturality_apply ι
    ((smallEtalePostcomp B S hS g hg).obj V') (pushLift B S hS g hg V' t w') m
  have hn2 := (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber_naturality_apply ι V w q
  exact ⟨V', w', m, hn1.symm.trans (h2.trans hn2)⟩

/-- Sections `s` over `V` and `n` over `V'` of a presheaf of sets on the small étale site with the
same germ at a point have the same restriction to a neighbourhood of the point. -/
private theorem exists_map_eq_of_toPresheafFiber_eq {Y : AlgebraicSpaces B S hS}
    (Φ : (SmallEtale.topology B S hS Y.1).Point.{u}) {P : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type u}
    {V V' : SmallEtale B S hS Y.1} (w : Φ.fiber.obj V) (w' : Φ.fiber.obj V')
    (s : P.obj (op V)) (n : P.obj (op V'))
    (h : Φ.toPresheafFiber V w P s = Φ.toPresheafFiber V' w' P n) :
    ∃ (V₁ : SmallEtale B S hS Y.1) (a : V₁ ⟶ V) (b : V₁ ⟶ V') (w₁ : Φ.fiber.obj V₁),
      Φ.fiber.map a w₁ = w ∧ P.map a.op s = P.map b.op n := by
  obtain ⟨E₀, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs
    (C := Φ.fiber.Elements) (Φ.fiber.elementsMk V w) (Φ.fiber.elementsMk V' w')
  have ha := Φ.toPresheafFiber_w_apply a.hom E₀.val P s
  have hb := Φ.toPresheafFiber_w_apply b.hom E₀.val P n
  rw [a.map_val] at ha
  rw [b.map_val] at hb
  rw [← ha, ← hb] at h
  obtain ⟨V₁, c, w₁, hc, hcs⟩ := (Φ.toPresheafFiber_eq_iff' E₀.obj E₀.val _ _).1 h
  refine ⟨V₁, c ≫ a.hom, c ≫ b.hom, w₁, ?_, ?_⟩
  · rw [Functor.map_comp, types_comp_apply, hc, a.map_val]
  · simpa only [op_comp, Functor.map_comp, types_comp_apply] using hcs

/-- A section of `M|_Y` over a chart `V` of `Y` lies in `N` if its germ at every lift of every
geometric point of `X` lies in the set of germs of `N`. -/
theorem mem_of_forall_germ_mem_etaleGermSet
    (N : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule) (V : SmallEtale B S hS Y.1)
    (s : M.val.obj (op ((smallEtalePostcomp B S hS g hg).obj V)))
    (h : ∀ (x : GeometricPoint B S hS X.1) (t : GeometricPointLift B S hS g.hom x)
      (w : (liftSitePoint B S hS g t).fiber.obj V),
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber ((smallEtalePostcomp B S hS g hg).obj V)
        (pushLift B S hS g hg V t w) (etaleModuleSectionsPresheaf B S hS M) s ∈
          etaleGermSet B S hS g hg N t) :
    s ∈ N.obj (op V) := by
  refine mem_of_forall_germ_mem B S hS N V s fun y p ↦ ?_
  let x : GeometricPoint B S hS X.1 := geometricPointMap g.hom y
  let t : GeometricPointLift B S hS g.hom x := ⟨y.val.value, rfl⟩
  let Φ := liftSitePoint B S hS g t
  let P := etaleModuleSectionsPresheaf B S hS M
  let w : Φ.fiber.obj V := p
  obtain ⟨V', w', n, hn, he⟩ := h x t w
  have hι := restrictionPresheafFiberIso_hom_toPresheafFiber_apply B S hS g hg t P
  have heq : Φ.toPresheafFiber V w ((smallEtalePostcomp B S hS g hg).op ⋙ P) s =
      Φ.toPresheafFiber V' w' ((smallEtalePostcomp B S hS g hg).op ⋙ P) n :=
    (ConcreteCategory.bijective_of_isIso
      ((restrictionPresheafFiberIso (A := Type u) B S hS g hg t).app P).hom).1
      ((hι V w s).trans (he.symm.trans (hι V' w' n).symm))
  obtain ⟨V₁, a, b, w₁, hw₁, e⟩ := exists_map_eq_of_toPresheafFiber_eq B S hS Φ
    (P := (smallEtalePostcomp B S hS g hg).op ⋙ P) w w' s n heq
  have e' : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.map a.op s =
      ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.map b.op n := e
  refine ⟨V₁, a, w₁, hw₁, ?_⟩
  rw [e']
  exact N.map_mem b.op hn

/-- A lift `t` of `x̄` along `g` and a lift of `t` along `k` give a lift of `x̄` along `k ≫ g`. -/
def GeometricPointLift.comp {Y' : AlgebraicSpaces B S hS} (k : Y' ⟶ Y)
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x)
    (t' : GeometricPointLift B S hS k.hom (liftGeometricPoint B S hS g t)) :
    GeometricPointLift B S hS (k ≫ g).hom x :=
  ⟨t'.1, by
    change g.hom.app _ (k.hom.app _ t'.1) = _
    rw [t'.2]
    exact t.2⟩

/-- Let `k : Y' ⟶ Y` be étale and let `t'` be a lift of `t` to `Y'`. The set of germs at `t'` of the
restriction of `N` along `k` is the set of germs of `N` at `t`. -/
theorem etaleGermSet_along {Y' : AlgebraicSpaces B S hS} (k : Y' ⟶ Y)
    (hk : IsEtale B S hS k.hom) (hkg : IsEtale B S hS (k ≫ g).hom)
    (N : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule)
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS g.hom x)
    (t' : GeometricPointLift B S hS k.hom (liftGeometricPoint B S hS g t)) :
    etaleGermSet B S hS (k ≫ g) hkg (etaleSubmoduleAlong B S hS k hk g hg hkg N)
        (GeometricPointLift.comp B S hS g k t t') =
      etaleGermSet B S hS g hg N t := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro e ⟨V', w', n, hn, rfl⟩
    refine ⟨(smallEtalePostcomp B S hS k hk).obj V', ⟨w'.1, ?_⟩, n, hn, rfl⟩
    change k.hom.app _ (V'.obj.hom.app _ w'.1) = t.1
    have := w'.2
    change V'.obj.hom.app _ w'.1 = t'.1 at this
    rw [this]
    exact t'.2
  · rintro e ⟨V, w, n, hn, rfl⟩
    let ΦY := liftSitePoint B S hS g t
    obtain ⟨V', w', m, h2'⟩ := exists_toPresheafFiber_pushLift_eq B S hS k hk t'
      N.toSubfunctor.ι V w ⟨n, hn⟩
    let P := etaleModuleSectionsPresheaf B S hS M
    let ιg := (restrictionPresheafFiberIso (A := Type u) B S hS g hg t).app P
    have h3 := congrArg ιg.hom h2'
    have hg1 : ιg.hom (ΦY.toPresheafFiber ((smallEtalePostcomp B S hS k hk).obj V')
          (pushLift B S hS k hk V' t' w') ((smallEtalePostcomp B S hS g hg).op ⋙ P) m.1) = _ :=
      restrictionPresheafFiberIso_hom_toPresheafFiber_apply B S hS g hg t P _
        (pushLift B S hS k hk V' t' w') m.1
    exact ⟨V', w', m.1, m.2, hg1.symm.trans (h3.trans
      (restrictionPresheafFiberIso_hom_toPresheafFiber_apply B S hS g hg t P V w n))⟩

/-- Let `N ⊆ M|_Y` and `N' ⊆ M|_{Y'}` for étale morphisms `Y ⟶ X` and `Y' ⟶ X`. If at all lifts of
all geometric points of `X` the germs of `N'` are germs of `N`, then the restriction of sections of
`M` along every morphism over `X` from a chart of `Y` to a chart of `Y'` maps `N'` into `N`. -/
theorem map_mem_of_etaleGermSet_subset {Y' : AlgebraicSpaces B S hS} (g' : Y' ⟶ X)
    (hg' : IsEtale B S hS g'.hom)
    (N : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule)
    (N' : ((etaleModulePullback.{u, u} B S hS g' hg').obj M).Submodule)
    (h : ∀ (x : GeometricPoint B S hS X.1) (t : GeometricPointLift B S hS g.hom x)
      (t' : GeometricPointLift B S hS g'.hom x),
      etaleGermSet B S hS g' hg' N' t' ⊆ etaleGermSet B S hS g hg N t)
    (V : SmallEtale B S hS Y.1) (V' : SmallEtale B S hS Y'.1)
    (φ : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g' hg').obj V')
    (n : M.val.obj (op ((smallEtalePostcomp B S hS g' hg').obj V'))) (hn : n ∈ N'.obj (op V')) :
    M.val.map φ.op n ∈ N.obj (op V) := by
  refine mem_of_forall_germ_mem_etaleGermSet B S hS g hg N V _ fun x t w ↦ ?_
  let a := (etaleSitePoint B S hS X.1 x X.2).fiber.map φ (pushLift B S hS g hg V t w)
  have ha : (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber
      ((smallEtalePostcomp B S hS g hg).obj V) (pushLift B S hS g hg V t w)
      (etaleModuleSectionsPresheaf B S hS M) (M.val.map φ.op n) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber
        ((smallEtalePostcomp B S hS g' hg').obj V') a (etaleModuleSectionsPresheaf B S hS M) n :=
    (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber_w_apply φ (pushLift B S hS g hg V t w)
      (etaleModuleSectionsPresheaf B S hS M) n
  rw [ha]
  let t' : GeometricPointLift B S hS g'.hom x := ⟨V'.obj.hom.app _ a.1, a.2⟩
  let w' : (liftSitePoint B S hS g' t').fiber.obj V' := ⟨a.1, rfl⟩
  exact h x t t' (germ_mem_etaleGermSet B S hS g' hg' N' t' V' w' n hn)

/-- The set of germs does not change under the transport along an equality of étale morphisms. -/
theorem etaleGermSet_etaleSubmoduleCongr {a b : Y ⟶ X} (hab : a = b)
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (N : ((etaleModulePullback.{u, u} B S hS a ha).obj M).Submodule)
    {x : GeometricPoint B S hS X.1} (t : GeometricPointLift B S hS a.hom x)
    (t' : GeometricPointLift B S hS b.hom x) (htt : t.1 = t'.1) :
    etaleGermSet B S hS b hb (etaleSubmoduleCongr B S hS hab ha hb N) t' =
      etaleGermSet B S hS a ha N t := by
  subst hab
  obtain rfl : t = t' := Subtype.ext htt
  rfl

end GermSet

end AlgebraicGeometry.Space

end
