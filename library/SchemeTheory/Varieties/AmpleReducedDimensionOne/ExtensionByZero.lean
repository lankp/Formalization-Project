/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/Sections.lean and
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/TwistedUnit.lean and
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/ReducedCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one, reduced to the
declarations that this library needs; the hypothesis of the main result; proofs; names of modules.
-/
module

public import SchemeTheory.Divisors.FiniteTrivialize.Basic
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator

/-!
# Extension by zero of sections across a closed subscheme

Let `I₁` and `I₂` be ideal sheaves with `I₁ ⊓ I₂ = ⊥` on a scheme `X`, and let `L` be an invertible
sheaf on `X`. A section of the restriction of `L` to the closed subscheme of `I₂`, which vanishes on
the closed subscheme of `I₁ ⊔ I₂`, is the restriction of exactly one section of `L` that vanishes on
the closed subscheme of `I₁`.

## Main results

* `DCAG.AffineClosedUnion.existsUnique_unit_app_eq_of_inf_eq_bot`: the extension.
* `DCAG.AffineClosedUnion.existsUnique_unit_app_eq_of_closeds_sup_eq_top`: the extension for
  two closed subsets that cover a reduced scheme.

## References

* [Stacks, Tag 09NW]
* [Stacks, Tag 09NX]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible
open DCAG.RingedSpace (pullbackUnit pullbackUnit_smul pullbackUnit_restrict)
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AffineClosedUnion

variable {X : Scheme.{u}}

/-- The support of the vanishing ideal sheaf of a closed subset is the closed subset. -/
theorem support_vanishingIdeal (A : Closeds X) : (vanishingIdeal A).support = A :=
  Closeds.ext (coe_support_vanishingIdeal A)

/-- Two ideal sheaves on a reduced scheme whose supports cover it have zero intersection. -/
theorem inf_eq_bot_of_sup_support_eq_top [IsReduced X] {I J : X.IdealSheafData}
    (h : I.support ⊔ J.support = ⊤) : I ⊓ J = ⊥ :=
  support_eq_top_iff.mp <| top_le_iff.mp <|
    h.symm.le.trans (sup_le (support_antitone inf_le_left) (support_antitone inf_le_right))

/-- A function on an affine open subset vanishes on the closed subscheme of `I` if and only if it is
in the ideal of `I`. -/
private theorem app_subschemeι_eq_zero_iff (I : X.IdealSheafData) (U : X.affineOpens)
    (x : Γ(X, U.1)) : (I.subschemeι.app U.1).hom x = 0 ↔ x ∈ I.ideal U := by
  rw [← ker_subschemeι_app, RingHom.mem_ker]

section Generator

/-- Multiplication by a generator of a sheaf of modules is bijective. -/
theorem bijective_smul_generator {Y : RingedSpace.{u, u}}
    {L : _root_.SheafOfModules.{u} (structureSheafRing Y)} {U : Opens Y.carrier}
    (s : GeneratorSections Y L U) :
    Function.Bijective fun c : Y.presheaf.obj (op U) ↦ c • s.val := by
  have h := s.property U le_rfl
  rwa [generator_restrict_self L U s] at h

variable {Y : Scheme.{u}} (f : Y ⟶ X)
  (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [hL : DCAG.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]
  {U : X.Opens} (s : GeneratorSections X.toRingedSpace L U)

/-- The restriction of the multiple `c • s` of a generator to `Y` vanishes if and only if the
restriction of `c` does. -/
theorem pullbackUnit_smul_generator_eq_zero_iff (c : X.toRingedSpace.presheaf.obj (op U)) :
    pullbackUnit f.toLRSHom.toShHom L (op U) (c • s.val) = 0 ↔ (f.app U).hom c = 0 := by
  have h := (bijective_smul_generator (pullbackGenerator f L hL U s)).injective.eq_iff
    (a := (f.app U).hom c) (b := 0)
  refine Iff.trans (Eq.congr ?_ ?_) h
  · exact pullbackUnit_smul f.toLRSHom.toShHom L (op U) c s.val
  · exact (zero_smul Γ(Y, f ⁻¹ᵁ U) (pullbackGenerator f L hL U s).val).symm

omit hL in
/-- If the function `c` vanishes on `Y`, then so does every multiple `c • x` of a section. -/
theorem pullbackUnit_smul_eq_zero {c : X.toRingedSpace.presheaf.obj (op U)}
    (hc : (f.app U).hom c = 0) (x : L.val.obj (op U)) :
    pullbackUnit f.toLRSHom.toShHom L (op U) (c • x) = 0 := by
  let y : ((modulePullback f.toLRSHom.toShHom).obj L).val.obj (op (f ⁻¹ᵁ U)) :=
    pullbackUnit f.toLRSHom.toShHom L (op U) x
  exact (pullbackUnit_smul f.toLRSHom.toShHom L (op U) c x).trans
    ((congrArg (fun r : Γ(Y, f ⁻¹ᵁ U) ↦ r • y) hc).trans (zero_smul Γ(Y, f ⁻¹ᵁ U) y))

/-- Every point of an open subset `V` has an affine open neighborhood in `V` over which a given
invertible sheaf has a generator. -/
theorem exists_isAffineOpen_nonempty_generatorSections {V : X.Opens} {x : X} (hx : x ∈ V) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ U.1 ≤ V ∧
      Nonempty (GeneratorSections X.toRingedSpace L U.1) := by
  obtain ⟨W, hxW, a, ha⟩ := exists_bijective_smul_of_isInvertible (X := X.toRingedSpace) L x
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ V from ⟨hxW, hx⟩)
  exact ⟨⟨U, hU⟩, hxU, hUW.trans inf_le_right,
    ⟨generatorRestrict L (hUW.trans inf_le_left) ⟨a, fun V' h ↦ ha V' h⟩⟩⟩

end Generator

section Extension

variable {I₁ I₂ : X.IdealSheafData} (h : I₁ ⊓ I₂ = ⊥)
  (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [hL : DCAG.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]

include h in
/-- Let `I₁` and `I₂` have zero intersection and let `L` have a generator over the affine open
subset `U`. A section of `L` over `U` that vanishes on both closed subschemes is zero. -/
private theorem eq_zero_of_generator (U : X.affineOpens)
    (s : GeneratorSections X.toRingedSpace L U.1) (c : L.val.obj (op U.1))
    (h₁ : pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op U.1) c = 0)
    (h₂ : pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op U.1) c = 0) : c = 0 := by
  obtain ⟨γ, rfl⟩ := (bijective_smul_generator s).surjective c
  have hγ : γ ∈ (I₁ ⊓ I₂).ideal U := by
    rw [ideal_inf]
    exact ⟨(app_subschemeι_eq_zero_iff I₁ U γ).1
      ((pullbackUnit_smul_generator_eq_zero_iff _ L s γ).1 h₁),
      (app_subschemeι_eq_zero_iff I₂ U γ).1
      ((pullbackUnit_smul_generator_eq_zero_iff _ L s γ).1 h₂)⟩
  rw [h] at hγ
  obtain rfl : γ = 0 := hγ
  exact zero_smul Γ(X, U.1) s.val

/-- Let `L` have a generator over the affine open subset `U`. A section over `U` of the restriction
of `L` to the closed subscheme of `I₂`, which vanishes on that of `I₁ ⊔ I₂`, is the restriction of a
section of `L` that vanishes on the closed subscheme of `I₁`. -/
private theorem exists_of_generator (U : X.affineOpens)
    (s : GeneratorSections X.toRingedSpace L U.1)
    (b : ((modulePullback I₂.subschemeι.toLRSHom.toShHom).obj L).val.obj
      (op (I₂.subschemeι ⁻¹ᵁ U.1)))
    (hb : pullbackUnit (inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂)).toLRSHom.toShHom _ _ b = 0) :
    ∃ c : L.val.obj (op U.1),
      pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op U.1) c = 0 ∧
        pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op U.1) c = b := by
  have hX : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
    (structureSheafRing X.toRingedSpace).property L := hL
  have hL₂ := DCAG.RingedSpace.modulePullback_isInvertible I₂.subschemeι.toLRSHom.toShHom L
  let s₂ := pullbackGenerator I₂.subschemeι L hL U.1 s
  obtain ⟨β, rfl⟩ := (bijective_smul_generator s₂).surjective b
  obtain ⟨q, rfl⟩ := I₂.subschemeι_app_surjective U β
  have hβ := (pullbackUnit_smul_generator_eq_zero_iff _ _ (hL := hL₂) s₂ _).1 hb
  have hq : q ∈ (I₁ ⊔ I₂).ideal U := by
    rw [← app_subschemeι_eq_zero_iff]
    have key : ∀ k, inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂) ≫ I₂.subschemeι = k →
        (k.app U.1).hom q = 0 := by
      rintro _ rfl
      exact hβ
    exact key _ (inclusion_subschemeι _)
  rw [ideal_sup] at hq
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hq
  refine ⟨x • s.val, (pullbackUnit_smul_generator_eq_zero_iff _ L s x).2
    ((app_subschemeι_eq_zero_iff I₁ U x).2 hx), ?_⟩
  refine (pullbackUnit_smul I₂.subschemeι.toLRSHom.toShHom L (op U.1) x s.val).trans ?_
  refine congrArg (fun r : Γ(I₂.subscheme, I₂.subschemeι ⁻¹ᵁ U.1) ↦ r • s₂.val) ?_
  exact ((map_add _ x y).trans
    ((congrArg _ ((app_subschemeι_eq_zero_iff I₂ U y).2 hy)).trans (add_zero _))).symm

include h in
/-- If the ideal sheaves have zero intersection, a section of an invertible sheaf that vanishes on
both closed subschemes is zero. -/
theorem eq_zero_of_pullbackUnit_eq_zero (V : X.Opens) (c : L.val.obj (op V))
    (h₁ : pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op V) c = 0)
    (h₂ : pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op V) c = 0) : c = 0 := by
  choose U hxU hUV s using fun x : V ↦ exists_isAffineOpen_nonempty_generatorSections L x.2
  refine (show TopCat.Sheaf AddCommGrpCat.{u} X from
    ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩).eq_of_locally_eq'
    (fun x ↦ (U x).1) V (fun x ↦ homOfLE (hUV x))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩) c 0 fun x ↦ ?_
  refine (eq_zero_of_generator h L (U x) (s x).some _ ?_ ?_).trans (map_zero _).symm
  · exact (pullbackUnit_restrict _ L (homOfLE (hUV x)).op c).symm.trans
      ((congrArg _ h₁).trans (map_zero _))
  · exact (pullbackUnit_restrict _ L (homOfLE (hUV x)).op c).symm.trans
      ((congrArg _ h₂).trans (map_zero _))

include h in
/-- If the ideal sheaves have zero intersection, a section of an invertible sheaf is determined by
its restrictions to the two closed subschemes. -/
theorem eq_of_pullbackUnit_eq {V : X.Opens} {c d : L.val.obj (op V)}
    (h₁ : pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op V) c =
      pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op V) d)
    (h₂ : pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op V) c =
      pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op V) d) : c = d :=
  sub_eq_zero.1 <| eq_zero_of_pullbackUnit_eq_zero h L V (c - d)
    ((map_sub _ c d).trans (sub_eq_zero.2 h₁)) ((map_sub _ c d).trans (sub_eq_zero.2 h₂))

/-- Restriction along two inclusions depends only on the open subsets at the ends. -/
private theorem map_map_eq {T : TopCat.{u}} (P : T.Presheaf AddCommGrpCat.{u}) {A B B' C : Opens T}
    (i : A ⟶ B) (j : B ⟶ C) (i' : A ⟶ B') (j' : B' ⟶ C) (t : P.obj (op C)) :
    P.map i.op (P.map j.op t) = P.map i'.op (P.map j'.op t) := by
  have h : P.map j.op ≫ P.map i.op = P.map j'.op ≫ P.map i'.op := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom h t

omit hL in
/-- The restriction of sections commutes with the inclusion of an open subset. -/
private theorem pullbackUnit_map {Y : Scheme.{u}} (f : Y ⟶ X) {U V : X.Opens} (i : U ⟶ V)
    (c : L.val.obj (op V)) (d : L.val.obj (op U)) (hc : L.val.presheaf.map i.op c = d) :
    pullbackUnit f.toLRSHom.toShHom L (op U) d =
      ((modulePullback f.toLRSHom.toShHom).obj L).val.presheaf.map
        ((Opens.map f.base).map i).op (pullbackUnit f.toLRSHom.toShHom L (op V) c) :=
  hc ▸ (pullbackUnit_restrict _ L i.op c).symm

omit hL in
/-- If a section `b` of the pullback of `L` is locally the pullback of the restrictions of `d`, then
it is the pullback of `d`. -/
private theorem pullbackUnit_eq_of_forall {Z : Scheme.{u}} (f : Z ⟶ X) {ι : Type u} {V : X.Opens}
    {U : ι → X.Opens} (i : ∀ x, U x ⟶ V) (hcov : V ≤ ⨆ x, U x) (d : L.val.obj (op V))
    (b : ((modulePullback f.toLRSHom.toShHom).obj L).val.obj (op (f ⁻¹ᵁ V)))
    (h : ∀ x, pullbackUnit f.toLRSHom.toShHom L (op (U x)) (L.val.presheaf.map (i x).op d) =
      ((modulePullback f.toLRSHom.toShHom).obj L).val.presheaf.map
        ((Opens.map f.base).map (i x)).op b) :
    pullbackUnit f.toLRSHom.toShHom L (op V) d = b :=
  (show TopCat.Sheaf AddCommGrpCat.{u} Z from
    ⟨_, SheafOfModules.isSheaf ((modulePullback f.toLRSHom.toShHom).obj L)⟩).eq_of_locally_eq'
      (fun x ↦ f ⁻¹ᵁ U x) (f ⁻¹ᵁ V) (fun x ↦ (Opens.map f.base).map (i x))
      ((f.preimage_mono hcov).trans (f.preimage_iSup _).le) _ _
      fun x ↦ (pullbackUnit_map L _ _ d _ rfl).symm.trans (h x)

include h in
/-- Let `I₁` and `I₂` have zero intersection. A section over `V` of the restriction of `L` to the
closed subscheme of `I₂`, which vanishes on that of `I₁ ⊔ I₂`, is the restriction of a section of
`L` that vanishes on the closed subscheme of `I₁`. -/
private theorem exists_pullbackUnit_eq (V : X.Opens)
    (b : ((modulePullback I₂.subschemeι.toLRSHom.toShHom).obj L).val.obj
      (op (I₂.subschemeι ⁻¹ᵁ V)))
    (hb : pullbackUnit (inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂)).toLRSHom.toShHom _ _ b = 0) :
    ∃ c : L.val.obj (op V),
      pullbackUnit I₁.subschemeι.toLRSHom.toShHom L (op V) c = 0 ∧
        pullbackUnit I₂.subschemeι.toLRSHom.toShHom L (op V) c = b := by
  let L₂ := (modulePullback I₂.subschemeι.toLRSHom.toShHom).obj L
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩
  choose U hxU hUV s using fun x : V ↦ exists_isAffineOpen_nonempty_generatorSections L x.2
  have hcov : V ≤ ⨆ x, (U x).1 := fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU _⟩
  choose c hc₁ hc₂ using fun x ↦ exists_of_generator L (I₁ := I₁) (U x) (s x).some
    (L₂.val.presheaf.map ((Opens.map I₂.subschemeι.base).map (homOfLE (hUV x))).op b)
    ((pullbackUnit_map L₂ _ _ b _ rfl).trans ((congrArg _ hb).trans (map_zero _)))
  have hcompat : TopCat.Presheaf.IsCompatible F.obj (fun x ↦ (U x).1) c := by
    intro x y
    refine eq_of_pullbackUnit_eq h L ?_ ?_
    · refine (pullbackUnit_map L _ _ (c x) _ rfl).trans (Eq.trans ?_
        (pullbackUnit_map L _ _ (c y) _ rfl).symm)
      exact ((congrArg _ (hc₁ x)).trans (map_zero _)).trans
        ((congrArg _ (hc₁ y)).trans (map_zero _)).symm
    · refine (pullbackUnit_map L _ _ (c x) _ rfl).trans (Eq.trans ?_
        (pullbackUnit_map L _ _ (c y) _ rfl).symm)
      refine (congrArg _ (hc₂ x)).trans (Eq.trans ?_ (congrArg _ (hc₂ y)).symm)
      exact map_map_eq L₂.val.presheaf _ _ _ _ b
  obtain ⟨d, hd, -⟩ := F.existsUnique_gluing' _ V (fun x ↦ homOfLE (hUV x)) hcov c hcompat
  refine ⟨d, pullbackUnit_eq_of_forall L _ (fun x ↦ homOfLE (hUV x)) hcov d 0 fun x ↦ ?_,
    pullbackUnit_eq_of_forall L _ (fun x ↦ homOfLE (hUV x)) hcov d b fun x ↦ ?_⟩
  · exact (congrArg _ (hd x)).trans ((hc₁ x).trans (map_zero _).symm)
  · exact (congrArg _ (hd x)).trans (hc₂ x)

end Extension

variable (L : X.Modules)

/-- Let `f : Y ⟶ X` be a morphism of schemes and `c` a section of `L` over `V`. The unit `L ⟶ f_*
f^* L` maps `c` to `b` if and only if the restriction `pullbackUnit` of `c` along `f` is `b`. -/
theorem unit_app_eq_iff {Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens) (c : Γ(L, V))
    (b : Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ V)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app V c = b ↔
      pullbackUnit f.toLRSHom.toShHom L (op V) c = b :=
  Iff.rfl

/-- Let `b` be a section of `f^* L` over `V`. If the unit `f^* L ⟶ g_* g^* f^* L` maps `b` to zero,
then the restriction `pullbackUnit` of `b` along `g` is zero. -/
private theorem pullbackUnit_eq_zero {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (V : Y.Opens)
    (b : Γ((Scheme.Modules.pullback f).obj L, V))
    (hb : ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      ((Scheme.Modules.pullback f).obj L)).app V b = 0) :
    pullbackUnit g.toLRSHom.toShHom ((modulePullback f.toLRSHom.toShHom).obj L) (op V) b = 0 :=
  have h : pullbackUnit g.toLRSHom.toShHom ((Scheme.Modules.pullback f).obj L) (op V) b = 0 :=
    (unit_app_eq_iff _ g V b 0).1 hb
  h

variable [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- Let `I₁` and `I₂` be ideal sheaves with zero intersection and let `L` be an invertible sheaf. A
section of the restriction of `L` to the closed subscheme of `I₂`, which vanishes on the closed
subscheme of `I₁ ⊔ I₂`, is the restriction of exactly one section of `L` that vanishes on the closed
subscheme of `I₁`. -/
theorem existsUnique_unit_app_eq_of_inf_eq_bot {I₁ I₂ : X.IdealSheafData} (h : I₁ ⊓ I₂ = ⊥)
    (V : X.Opens) (b : Γ((Scheme.Modules.pullback I₂.subschemeι).obj L, I₂.subschemeι ⁻¹ᵁ V))
    (hb : ((Scheme.Modules.pullbackPushforwardAdjunction
      (inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂))).unit.app
        ((Scheme.Modules.pullback I₂.subschemeι).obj L)).app (I₂.subschemeι ⁻¹ᵁ V) b = 0) :
    ∃! c : Γ(L, V),
      ((Scheme.Modules.pullbackPushforwardAdjunction I₁.subschemeι).unit.app L).app V c = 0 ∧
        ((Scheme.Modules.pullbackPushforwardAdjunction I₂.subschemeι).unit.app L).app V c = b := by
  have hL : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L := ‹_›
  obtain ⟨c, h₁, h₂⟩ := exists_pullbackUnit_eq h L (hL := hL) V b
    (pullbackUnit_eq_zero L I₂.subschemeι _ _ b hb)
  refine ⟨c, ⟨(unit_app_eq_iff L _ V c 0).2 h₁, (unit_app_eq_iff L _ V c b).2 h₂⟩, fun d hd ↦
    eq_of_pullbackUnit_eq h L (hL := hL) ?_ ?_⟩
  · exact ((unit_app_eq_iff L _ V d 0).1 hd.1).trans h₁.symm
  · exact ((unit_app_eq_iff L _ V d b).1 hd.2).trans h₂.symm

/-- Let closed subsets `A` and `B` cover a reduced scheme and let `L` be an invertible sheaf. A
section of the restriction of `L` to the reduced subscheme `B`, which vanishes on the
scheme-theoretic intersection with `A`, is the restriction of exactly one section of `L` that
vanishes on the reduced subscheme `A`. -/
theorem existsUnique_unit_app_eq_of_closeds_sup_eq_top [IsReduced X] {A B : Closeds X}
    (hAB : A ⊔ B = ⊤) (V : X.Opens)
    (b : Γ((Scheme.Modules.pullback (vanishingIdeal B).subschemeι).obj L,
      (vanishingIdeal B).subschemeι ⁻¹ᵁ V))
    (hb : ((Scheme.Modules.pullbackPushforwardAdjunction
      (inclusion (le_sup_right : vanishingIdeal B ≤ vanishingIdeal A ⊔ vanishingIdeal B))).unit.app
        ((Scheme.Modules.pullback (vanishingIdeal B).subschemeι).obj L)).app
          ((vanishingIdeal B).subschemeι ⁻¹ᵁ V) b = 0) :
    ∃! c : Γ(L, V),
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (vanishingIdeal A).subschemeι).unit.app L).app V c = 0 ∧
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (vanishingIdeal B).subschemeι).unit.app L).app V c = b :=
  existsUnique_unit_app_eq_of_inf_eq_bot L (inf_eq_bot_of_sup_support_eq_top
    (by rw [support_vanishingIdeal, support_vanishingIdeal, hAB])) V b hb

end DCAG.AffineClosedUnion
