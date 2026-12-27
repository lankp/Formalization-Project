/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.InfinitesimalNeighbourhoodMorphisms
public import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.BaseChange.PushComp
import FourierMukai.DirectImageLocalization.PhantomCriterion
import FourierMukai.DirectImageLocalization.ProperDirectImage
import FourierMukai.ForMathlib.CategoryTheory.Comma.ArrowZero
import FourierMukai.ForStacks.CategoryTheory.Triangulated.VerdierQuotientLift
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricPointNeighborhoodLift
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedQuasiFiniteEtaleDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# Full faithfulness from a cofinal system of closed subspaces

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and let
`X₀` be a closed subspace of `X` with set of points `T`.  Suppose that each infinitesimal
neighbourhood of `f⁻¹(X₀)` lies in a closed subspace `Z` of `Y` such that `f` induces a proper
morphism `p : Z ⟶ X'` for which `Φ_p` is faithful.  Then `Φ^T_f` is fully faithful.

## Main results

* `FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_forall_exists`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Proposition 7.2.

## Tags

infinitesimal neighbourhood, derived direct image, Verdier quotient, fully faithful
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X} {T : Set (Pts X)}

/-- For a commutative square `a ≫ b = c ≫ d`, the functors `Rb_*Ra_*` and `Rd_*Rc_*` kill the same
morphisms. -/
private theorem push_map_push_map_eq_zero {V W W' : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X}
    {c : V ⟶ W'} {d : W' ⟶ X} (w : a ≫ b = c ≫ d) {E F : D B S hS V} {φ : E ⟶ F}
    (h : (push b).map ((push a).map φ) = 0) : (push d).map ((push c).map φ) = 0 := by
  let e : push a ⋙ push b ≅ push c ⋙ push d := (BaseChange.canonicalPushComp a b).symm ≪≫
    eqToIso (congrArg (fun k ↦ push k) w) ≪≫ BaseChange.canonicalPushComp c d
  exact (cancel_epi (e.hom.app E)).1 ((e.hom.naturality φ).symm.trans
    ((congrArg (· ≫ _) h).trans (zero_comp.trans comp_zero.symm)))

/-- The direct image of a zero morphism is zero. -/
private theorem push_map_eq_zero {V W : AlgebraicSpaces B S hS} (a : V ⟶ W) {E F : D B S hS V}
    {φ : E ⟶ F} (h : φ = 0) : (push a).map φ = 0 := by
  rw [h, Functor.map_zero]

/-- For `a ≫ b = c`, the direct image of `Ra_*(φ)` along `b` is isomorphic to `Rc_*(φ)`. -/
private def pushArrowIso {V W : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X} {c : V ⟶ X}
    (w : a ≫ b = c) {E F : D B S hS V} (φ : E ⟶ F) :
    Arrow.mk ((push b).map ((push a).map φ)) ≅ Arrow.mk ((push c).map φ) :=
  Arrow.isoOfNatIso ((BaseChange.canonicalPushComp a b).symm ≪≫
    eqToIso (congrArg (fun k ↦ push k) w)) (Arrow.mk φ)

/-- If `Φ^T_f` is faithful, every morphism of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*` factors
through an object killed by `Rf_*`. -/
private theorem exists_fac_of_faithful (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hT : IsClosed T) [(quotientPush f hX hf hT).Faithful]
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F)
    (hα : (push f).map α.hom = 0) :
    ∃ (K : _) (_ : supportedKernel f T K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α := by
  have h₀ : (supportedPush f hX hf hT).map α = 0 := by ext; exact hα
  have h₁ := (quotientPushIso f hX hf hT).hom.naturality α
  rw [h₀, comp_zero, Preadditive.IsIso.comp_right_eq_zero] at h₁
  exact ((supportedKernel f T).map_eq_zero_iff_exists_fac (toSupportedQuotient f T) α).1
    ((quotientPush f hX hf hT).map_injective
      (h₁.trans ((quotientPush f hX hf hT).map_zero _ _).symm))

/-- The map on points of a composite, at a point. -/
private theorem ptsMap_comp_apply' {V W : AlgebraicSpaces B S hS} (a : V ⟶ W) (b : W ⟶ X)
    (v : Pts V) : ptsMap (a ≫ b) v = ptsMap b (ptsMap a v) :=
  pointsMap_comp_apply B S hS a.hom b.hom v

/-- The infinitesimal neighbourhoods of `X₀` have the same points as `X₀`. -/
private theorem ptsMap_nthOrderNeighbourhoodInclusion_mem (X₀ : ClosedSubspaces B S hS X.1) (n : ℕ)
    (v : Pts (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X X₀ n))) :
    ptsMap (nthOrderNeighbourhoodInclusion B S hS X X₀ n) v ∈
      Set.range (pointsMap B S hS X₀.1.toFunctor X₀.1.ι) := by
  have h := (isThickening_preimage_nthOrderNeighbourhood B S hS X X₀ n).2.range_eq
  rw [range_pointsMap_subfunctor_preimage] at h
  exact h.ge (Set.mem_univ v)

/-- A closed immersion is proper. -/
private theorem isProperHom_of_isClosedImmersion {V W : AlgebraicSpaces B S hS} {i : V ⟶ W}
    (hi : IsClosedImmersion B S hS i.hom) : IsProperHom i :=
  isProper_of_isClosedImmersion B S hS V.2 W.2 _ hi

/-- A composite of proper morphisms is proper. -/
private theorem isProperHom_comp {V W : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X}
    (ha : IsProperHom a) (hb : IsProperHom b) : IsProperHom (a ≫ b) :=
  isProper_comp B S hS V.2 W.2 X.2 a.hom b.hom ha hb

/-- If `a ≫ b` is proper and `b` is a closed immersion, then `a` is proper. -/
private theorem isProperHom_of_comp {V W : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X}
    (h : IsProperHom (a ≫ b)) (hb : IsClosedImmersion B S hS b.hom) : IsProperHom a :=
  isProper_of_comp_of_isSeparated B S hS V.2 W.2 X.2 a.hom b.hom h
    (isProperHom_of_isClosedImmersion hb).1

/-- The morphism of infinitesimal neighbourhoods induced by a proper morphism is proper. -/
private theorem isProperHom_nthOrderNeighbourhoodPreimageMap (hf : IsProperHom f)
    (X₀ : ClosedSubspaces B S hS X.1) (n : ℕ) :
    IsProperHom (nthOrderNeighbourhoodPreimageMap f X₀ n) := by
  refine isProperHom_of_comp ?_ (isClosedImmersion_nthOrderNeighbourhoodInclusion X₀ n)
  rw [nthOrderNeighbourhoodPreimageMap_comp_inclusion]
  exact isProperHom_comp (isProperHom_of_isClosedImmersion
    (isClosedImmersion_nthOrderNeighbourhoodInclusion (preimageClosedSubspace f X₀) n)) hf

/-- The first half of the proof of Proposition 7.2.  Let `X₀` be a closed subspace of `X` with set
of points `T`, and `φ` a morphism of `D^b_{coh,|f|⁻¹(T)}(Y)` killed by `Rf_*`.  Then `φ` is
isomorphic to `R(iₘ)_*(ψ)` for some `m` and a morphism `ψ` of `D^b_coh(Yₘ)` killed by `R(pₘ)_*`,
where `Yₘ` is the `m`-th infinitesimal neighbourhood of `f⁻¹(X₀)` and `pₘ : Yₘ ⟶ Xₘ` is induced by
`f`. -/
private theorem exists_arrow_iso_and_push_eq_zero (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (X₀ : ClosedSubspaces B S hS X.1)
    (hX₀ : Set.range (pointsMap B S hS X₀.1.toFunctor X₀.1.ι) = T) {A A' : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T) A) (hA' : DbCohSupported Y (ptsMap f ⁻¹' T) A')
    (φ : A ⟶ A') (hφ : (push f).map φ = 0) :
    ∃ (m : ℕ) (C C' : D B S hS (closedSubspaceSpace B S hS Y
        (nthOrderNeighbourhood B S hS Y (preimageClosedSubspace f X₀) m))) (ψ : C ⟶ C'),
      DbCoh _ C ∧ DbCoh _ C' ∧ (push (nthOrderNeighbourhoodPreimageMap f X₀ m)).map ψ = 0 ∧
        Nonempty (Arrow.mk ((push (nthOrderNeighbourhoodInclusion B S hS Y
          (preimageClosedSubspace f X₀) m)).map ψ) ≅ Arrow.mk φ) := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hT : ptsMap f ⁻¹' T = Set.range (pointsMap B S hS (preimageClosedSubspace f X₀).1.toFunctor
      (preimageClosedSubspace f X₀).1.ι) :=
    hX₀ ▸ (range_pointsMap_subfunctor_preimage f.hom X₀.1).symm
  rw [hT] at hA hA'
  obtain ⟨n, C, C', ψ, hC, hC', ⟨e⟩⟩ :=
    exists_arrow_iso_push_nthOrderNeighbourhood hY (preimageClosedSubspace f X₀) hA hA' φ
  have hp := isProperHom_nthOrderNeighbourhoodPreimageMap hf X₀ n
  have hXn := isNoetherianSpace_nthOrderNeighbourhood hX X₀ n
  have h₁ : (push f).map ((push (nthOrderNeighbourhoodInclusion B S hS Y
      (preimageClosedSubspace f X₀) n)).map ψ) = 0 :=
    Arrow.eq_zero_of_iso ((push f).mapArrow.mapIso e.symm) hφ
  obtain ⟨m, hm, h⟩ := exists_push_nthOrderNeighbourhoodMap_eq_zero hX X₀ n
    (BaseChange.dbCoh_push_of_isProper _ hXn hp hC)
    (BaseChange.dbCoh_push_of_isProper _ hXn hp hC') ((push _).map ψ)
    (push_map_push_map_eq_zero (nthOrderNeighbourhoodPreimageMap_comp_inclusion f X₀ n).symm h₁)
  have hi := isProperHom_of_isClosedImmersion
    (isClosedImmersion_nthOrderNeighbourhoodMap (preimageClosedSubspace f X₀) hm)
  have hYm := isNoetherianSpace_nthOrderNeighbourhood hY (preimageClosedSubspace f X₀) m
  refine ⟨m, _, _, (push (nthOrderNeighbourhoodMap (preimageClosedSubspace f X₀) hm)).map ψ,
    BaseChange.dbCoh_push_of_isProper _ hYm hi hC, BaseChange.dbCoh_push_of_isProper _ hYm hi hC',
    push_map_push_map_eq_zero (nthOrderNeighbourhoodMap_comp_preimageMap f X₀ hm).symm h,
    ⟨pushArrowIso (nthOrderNeighbourhoodMap_comp_inclusion _ hm) ψ ≪≫ e⟩⟩

/-- The second half of the proof of Proposition 7.2.  Let `Z` be a closed subspace of `Y`, let
`p : Z ⟶ X'` be a proper morphism induced by `f` with `Φ_p` faithful, and let `ψ` be a morphism of
`D^b_{coh}(Z)` with support over `T` and `Rp_*(ψ) = 0`.  A morphism `φ` of
`D^b_{coh,|f|⁻¹(T)}(Y)` that is isomorphic to the direct image of `ψ` factors through an object of
the kernel of `Rf_*`. -/
private theorem exists_fac_of_arrow_iso {Z X' : AlgebraicSpaces B S hS} {i : Z ⟶ Y} {ι : X' ⟶ X}
    {p : Z ⟶ X'} (hY : IsNoetherianSpace Y) (hX' : IsNoetherianSpace X') (hp : IsProperHom p)
    (hT : IsClosed T) (hT' : IsClosed (ptsMap ι ⁻¹' T)) (hi : IsProperHom i)
    (w : p ≫ ι = i ≫ f) [(quotientPush p hX' hp hT').Faithful]
    {E F : (DbCohSupported Z (ptsMap p ⁻¹' (ptsMap ι ⁻¹' T))).FullSubcategory} (ψ : E ⟶ F)
    (hψ : (push p).map ψ.hom = 0) {A A' : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory}
    (φ : A ⟶ A') (e : Arrow.mk ((push i).map ψ.hom) ≅ Arrow.mk φ.hom) :
    ∃ (K : _) (_ : supportedKernel f T K) (a : A ⟶ K) (b : K ⟶ A'), a ≫ b = φ := by
  obtain ⟨K, hK, a, b, hab⟩ := exists_fac_of_faithful hX' hp hT' ψ hψ
  have hpre : ptsMap p ⁻¹' (ptsMap ι ⁻¹' T) = ptsMap i ⁻¹' (ptsMap f ⁻¹' T) := by
    ext z
    simp only [Set.mem_preimage, ← ptsMap_comp_apply', w]
  refine ⟨⟨(push i).obj K.obj, dbCohSupported_push i hY hi
    (hT.preimage (continuous_pointsMap B S hS f.hom)) _ (hpre ▸ K.property)⟩, ?_,
    ObjectProperty.homMk (e.inv.left ≫ (push i).map a.hom),
    ObjectProperty.homMk ((push i).map b.hom ≫ e.hom.right), ?_⟩
  · refine (IsZero.iff_id_eq_zero _).2 (((push f).map_id _).symm.trans ?_)
    refine (congrArg (push f).map ((push i).map_id K.obj)).symm.trans
      (push_map_push_map_eq_zero w ?_)
    exact push_map_eq_zero ι (hK.eq_of_src _ _)
  · ext
    have h₁ : e.inv.left ≫ (push i).map ψ.hom = φ.hom ≫ e.inv.right := e.inv.w
    have h₂ : e.inv.right ≫ e.hom.right = 𝟙 _ := congrArg (·.right) e.inv_hom_id
    have h₃ : (push i).map a.hom ≫ (push i).map b.hom = (push i).map ψ.hom :=
      ((push i).map_comp a.hom b.hom).symm.trans (congrArg (fun k ↦ (push i).map k.hom) hab)
    calc (e.inv.left ≫ (push i).map a.hom) ≫ (push i).map b.hom ≫ e.hom.right
        = (e.inv.left ≫ (push i).map a.hom ≫ (push i).map b.hom) ≫ e.hom.right := by
          simp only [Category.assoc]
      _ = φ.hom := by
          rw [h₃, h₁, Category.assoc, h₂]
          exact Category.comp_id _

/-- **Full faithfulness from a cofinal system of closed subspaces.**  Let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y`, and `X₀` a closed subspace of `X` with
set of points `T`.  Suppose that for every `n` there are a closed subspace `i : Z ⟶ Y` containing
the `n`-th infinitesimal neighbourhood of `f⁻¹(X₀)`, a monomorphism `ι : X' ⟶ X` through which the
`n`-th infinitesimal neighbourhood of `X₀` factors, and a proper morphism `p : Z ⟶ X'` induced by
`f`, such that `Φ_p` is faithful on the objects with support over `T`.  Then `Φ^T_f` is fully
faithful.

This is the argument of [Lan26m, Proposition 7.2] for a closed subspace of an arbitrary Noetherian
algebraic space. -/
theorem full_and_faithful_quotientPush_of_forall_exists (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (hT : IsClosed T)
    (X₀ : ClosedSubspaces B S hS X.1)
    (hX₀ : Set.range (pointsMap B S hS X₀.1.toFunctor X₀.1.ι) = T)
    (H : ∀ n : ℕ, ∃ (Z X' : AlgebraicSpaces B S hS) (i : Z ⟶ Y) (ι : X' ⟶ X) (p : Z ⟶ X')
      (hX' : IsNoetherianSpace X') (hp : IsProperHom p) (hT' : IsClosed (ptsMap ι ⁻¹' T))
      (a : closedSubspaceSpace B S hS Y
        (nthOrderNeighbourhood B S hS Y (preimageClosedSubspace f X₀) n) ⟶ Z)
      (e : closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X X₀ n) ⟶ X'),
      IsClosedImmersion B S hS i.hom ∧ Mono ι ∧ p ≫ ι = i ≫ f ∧
        a ≫ i = nthOrderNeighbourhoodInclusion B S hS Y (preimageClosedSubspace f X₀) n ∧
        e ≫ ι = nthOrderNeighbourhoodInclusion B S hS X X₀ n ∧
        (quotientPush p hX' hp hT').Faithful) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  refine (full_and_faithful_quotientPush_iff hX hf h hT).2 fun E F α hα ↦ ?_
  obtain ⟨n, C, C', ψ, hC, hC', hψ, ⟨e₁⟩⟩ :=
    exists_arrow_iso_and_push_eq_zero hX hf X₀ hX₀ E.property F.property α.hom hα
  obtain ⟨Z, X', i, ι, p, hX', hp, hT', a, e, hi, hι, w, ha, he, hΦ⟩ := H n
  have hi' := isProperHom_of_isClosedImmersion hi
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom p hX' hp
  have ha' : IsProperHom a := isProperHom_of_comp (ha ▸ isProperHom_of_isClosedImmersion
    (isClosedImmersion_nthOrderNeighbourhoodInclusion _ n)) hi
  have w' : a ≫ p = nthOrderNeighbourhoodPreimageMap f X₀ n ≫ e := by
    rw [← cancel_mono ι, Category.assoc, w, reassoc_of% ha, Category.assoc, he,
      nthOrderNeighbourhoodPreimageMap_comp_inclusion]
  have hs {G : D B S hS _} (hG : DbCoh _ G) :
      DbCohSupported Z (ptsMap p ⁻¹' (ptsMap ι ⁻¹' T)) ((push a).obj G) := by
    refine dbCohSupported_push a hZ ha' (hT'.preimage (continuous_pointsMap B S hS p.hom)) _
      ⟨hG, fun y _ ↦ ?_⟩
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← ptsMap_comp_apply',
      ← ptsMap_comp_apply', reassoc_of% w', he, ptsMap_comp_apply']
    exact hX₀ ▸ ptsMap_nthOrderNeighbourhoodInclusion_mem X₀ n _
  exact exists_fac_of_arrow_iso hY hX' hp hT hT' hi' w
    (ψ := ObjectProperty.homMk (X := ⟨_, hs hC⟩) (Y := ⟨_, hs hC'⟩) ((push a).map ψ))
    (push_map_push_map_eq_zero w'.symm (push_map_eq_zero e hψ)) α (pushArrowIso ha ψ ≪≫ e₁)

end FourierMukai.DirectImageLocalization
