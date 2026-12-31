/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupportSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.SheafAdjunctionOverPushforward

/-!
# Sheaves of modules on a closed subspace of a ringed space

Let `i : Z ⟶ X` be a morphism of ringed spaces that is a closed embedding with `𝒪_X ⟶ i_* 𝒪_Z`
surjective.

## Main definitions

* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`: such a morphism.
* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.opensFunctor`: the functor
  that sends an open subset `V` of `Z` to the largest open subset of `X` with preimage `V`.
* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.moduleDescend`: the functor
  from sheaves of `i_* 𝒪_Z`-modules on `X` to sheaves of modules on `Z`.
* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.moduleDescendAdjunction`: it
  is right adjoint to `i_*`.
* `ClosedQuotientMorphismOfRingedSpaces.moduleDescendCompPushforwardIso`: `i_*` after
  `moduleDescend` is the identity.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 0A74](https://stacks.math.columbia.edu/tag/0A74)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Topology TopologicalSpace
open TopologicalSpace.Opens

universe v u

namespace RingedSpaceModuleAdjunction

/-- A morphism of ringed spaces `i : Z ⟶ X` that is a closed embedding with `𝒪_X ⟶ i_* 𝒪_Z`
surjective. -/
structure ClosedQuotientMorphismOfRingedSpaces where
  /-- The target ringed space. -/
  X : AlgebraicGeometry.RingedSpace.{u}
  /-- The source ringed space. -/
  Z : AlgebraicGeometry.RingedSpace.{u}
  /-- The morphism from the closed ringed subspace to the ambient ringed space. -/
  i : Z ⟶ X
  /-- The underlying continuous map is a homeomorphism onto a closed subset. -/
  isClosedEmbedding : Topology.IsClosedEmbedding
    (((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map i).base)
  /-- The comorphism `𝒪_X ⟶ i_* 𝒪_Z` is surjective as a morphism of sheaves. -/
  isLocallySurjective : TopCat.Presheaf.IsLocallySurjective
    (((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map i).c)

namespace ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The kernel of `𝒪_X(U) → 𝒪_Z(i⁻¹(U))`. -/
noncomputable def kernelIdeal (U : Opens S.X) : Ideal (S.X.presheaf.obj (op U)) :=
  RingHom.ker
    (((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map S.i).c.app
      (op U)).hom

/-- The kernels of `𝒪_X(U) → 𝒪_Z(i⁻¹(U))` are compatible with restriction. -/
lemma map_mem_kernelIdeal {U V : (Opens S.X)ᵒᵖ} (f : U ⟶ V) (x : S.X.presheaf.obj U)
    (hx : x ∈ S.kernelIdeal U.unop) :
    S.X.presheaf.map f x ∈ S.kernelIdeal V.unop := by
  set c := ((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace
    (C := CommRingCat)).map S.i).c with hc
  have hx' : c.app U x = 0 := hx
  have h := NatTrans.naturality_apply c f x
  rw [hx', map_zero] at h
  exact h

/-- The continuous map of `i`. It is an abbreviation, so that lemmas on continuous maps apply. -/
noncomputable abbrev baseMap : S.Z.carrier ⟶ S.X.carrier :=
  ((AlgebraicGeometry.SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map S.i).base

/-- The space `Z` has the topology induced by `i`. -/
lemma isInducing_baseMap : IsInducing ⇑(ConcreteCategory.hom S.baseMap) :=
  S.isClosedEmbedding.isInducing

/-- The functor that sends an open subset `V` of `Z` to the largest open subset of `X` with preimage
`V`. -/
noncomputable def opensFunctor : Opens S.Z ⥤ Opens S.X := S.isInducing_baseMap.functor

/-- The functor `U ↦ i⁻¹(U)` is left adjoint to `opensFunctor`. -/
noncomputable def opensAdjunction : opensMap S.i ⊣ S.opensFunctor :=
  S.isInducing_baseMap.adjunction

/-- The preimage of `opensFunctor V` is `V`. -/
lemma opensMap_opensFunctor_obj (V : Opens S.Z) :
    (opensMap S.i).obj (S.opensFunctor.obj V) = V :=
  S.isInducing_baseMap.map_functorObj V

/-- An open subset `U` is contained in `opensFunctor V` if and only if `i⁻¹(U) ⊆ V`. -/
lemma le_opensFunctor_obj_iff {U : Opens S.X} {V : Opens S.Z} :
    U ≤ S.opensFunctor.obj V ↔ (opensMap S.i).obj U ≤ V :=
  S.isInducing_baseMap.le_functorObj_iff

/-- The point `i(z)` lies in `opensFunctor V` if and only if `z ∈ V`. -/
lemma baseMap_mem_opensFunctor_obj_iff (V : Opens S.Z) (z : S.Z.carrier) :
    ConcreteCategory.hom S.baseMap z ∈ S.opensFunctor.obj V ↔ z ∈ V :=
  S.isInducing_baseMap.mem_functorObj_iff V

/-- The functor `opensFunctor` preserves intersections. -/
lemma opensFunctor_obj_inf (V V' : Opens S.Z) :
    S.opensFunctor.obj (V ⊓ V') = S.opensFunctor.obj V ⊓ S.opensFunctor.obj V' := by
  refine le_antisymm (le_inf (S.opensFunctor.map (homOfLE inf_le_left)).le
      (S.opensFunctor.map (homOfLE inf_le_right)).le) (S.le_opensFunctor_obj_iff.2 ?_)
  exact le_inf (le_trans (fun x hx ↦ hx.1) (S.opensMap_opensFunctor_obj V).le)
    (le_trans (fun x hx ↦ hx.2) (S.opensMap_opensFunctor_obj V').le)

/-- The complement of the image of `i`. -/
noncomputable def opensComplRange : Opens S.X :=
  ⟨(Set.range ⇑(ConcreteCategory.hom S.baseMap))ᶜ,
    S.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The complement of the image of `i` is contained in `opensFunctor ⊥`. -/
lemma opensComplRange_le_opensFunctor_bot : S.opensComplRange ≤ S.opensFunctor.obj ⊥ :=
  S.le_opensFunctor_obj_iff.2 fun z hz ↦ absurd (Set.mem_range_self z) hz

/-- The complement of the image of `i` has empty preimage. -/
lemma opensMap_opensComplRange : (opensMap S.i).obj S.opensComplRange = ⊥ :=
  le_bot_iff.1 (S.le_opensFunctor_obj_iff.1 S.opensComplRange_le_opensFunctor_bot)

/-- The open subset `opensFunctor (i⁻¹(U))` is contained in the union of `U` and the complement of
the image of `i`. -/
lemma opensFunctor_opensMap_le_sup (U : Opens S.X) :
    S.opensFunctor.obj ((opensMap S.i).obj U) ≤
      U ⊔ (S.opensFunctor.obj ((opensMap S.i).obj U) ⊓ S.opensComplRange) := by
  intro x hx
  by_cases hr : x ∈ Set.range ⇑(ConcreteCategory.hom S.baseMap)
  · obtain ⟨z, rfl⟩ := hr
    exact Or.inl ((S.baseMap_mem_opensFunctor_obj_iff _ _).1 hx)
  · exact Or.inr ⟨hx, hr⟩

/-- The image under `opensFunctor` of the union of the `U k` is contained in the union of
`opensFunctor ⊥` and the `opensFunctor (U k)`. -/
lemma opensFunctor_obj_iSup_le {ι : Type u} (U : ι → Opens S.Z) :
    S.opensFunctor.obj (iSup U) ≤ S.opensFunctor.obj ⊥ ⊔ ⨆ i, S.opensFunctor.obj (U i) := by
  intro x hx
  by_cases hr : x ∈ Set.range ⇑(ConcreteCategory.hom S.baseMap)
  · obtain ⟨z, rfl⟩ := hr
    rw [S.baseMap_mem_opensFunctor_obj_iff] at hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact Or.inr (Opens.mem_iSup.2 ⟨i, (S.baseMap_mem_opensFunctor_obj_iff _ _).2 hi⟩)
  · exact Or.inl (S.opensComplRange_le_opensFunctor_bot hr)

/-- The sheaf of rings `i_* 𝒪_Z` on `X`. -/
noncomputable def pushedRingSheaf :
    Sheaf (Opens.grothendieckTopology S.X.carrier) RingCat.{u} :=
  pushOfRing S.baseMap (structureSheafRing S.Z)

/-- The ring `𝒪_Z(∅)` is zero. -/
lemma subsingleton_ringSheaf_bot : Subsingleton (S.Z.presheaf.obj (op (⊥ : Opens S.Z))) :=
  CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty S.Z.sheaf)

/-- The ring `(i_* 𝒪_Z)(W)` is zero if `i⁻¹(W)` is empty. -/
lemma subsingleton_pushedRingSheaf_obj (W : Opens S.X) (hW : (opensMap S.i).obj W = ⊥) :
    Subsingleton (S.pushedRingSheaf.obj.obj (op W)) := by
  have h : S.pushedRingSheaf.obj.obj (op W) =
      (structureSheafRing S.Z).obj.obj (op ((opensMap S.i).obj W)) := rfl
  rw [h, hW]
  exact S.subsingleton_ringSheaf_bot

/-- A presheaf of `i_* 𝒪_Z`-modules vanishes on `W` if `i⁻¹(W)` is empty. -/
lemma eq_zero_of_opensMap_eq_bot (M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj)
    (W : Opens S.X) (hW : (opensMap S.i).obj W = ⊥) (m : M.obj (op W)) : m = 0 := by
  calc m = (1 : S.pushedRingSheaf.obj.obj (op W)) • m := (one_smul _ _).symm
    _ = (0 : S.pushedRingSheaf.obj.obj (op W)) • m := by
      rw [(S.subsingleton_pushedRingSheaf_obj W hW).elim 1 0]
    _ = 0 := zero_smul _ _

/-- The restriction map of a presheaf from `A` to `B` does not depend on the inclusion. -/
lemma map_eq_map {T : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{max u v} T)
    {A B : (Opens T)ᵒᵖ} (f g : A ⟶ B) (x : ToType (P.obj A)) : P.map f x = P.map g x := by
  rw [Subsingleton.elim f g]

/-- Let `P` be a presheaf that vanishes on the open subsets with empty preimage in `Z`. Two sections
over `W'` are equal if `W'` is contained in an open subset with empty preimage. -/
private lemma eq_of_le_of_opensMap_eq_bot
    {P : TopCat.Presheaf AddCommGrpCat.{max u v} S.X.carrier}
    (hvan : ∀ W : Opens S.X, (opensMap S.i).obj W = ⊥ → ∀ x : ToType (P.obj (op W)), x = 0)
    {W W' : Opens S.X} (hW : (opensMap S.i).obj W = ⊥) (h : W' ≤ W)
    (x y : ToType (P.obj (op W'))) : x = y :=
  (hvan W' (eq_bot_mono ((opensMap S.i).monotone h) hW) x).trans
    (hvan W' (eq_bot_mono ((opensMap S.i).monotone h) hW) y).symm

/-- Let `P` be a sheaf on `X` that vanishes on the open subsets with empty preimage in `Z`, and let
`A` be covered by such an open subset `Z₀` and by open subsets `W k` of `A`. Sections over the `W k`
that agree on the intersections come from a unique section over `A`. -/
private lemma existsUnique_gluing_of_vanishing
    {P : TopCat.Presheaf AddCommGrpCat.{max u v} S.X.carrier} (hP : P.IsSheaf)
    (hvan : ∀ W : Opens S.X, (opensMap S.i).obj W = ⊥ → ∀ x : ToType (P.obj (op W)), x = 0)
    {ι : Type u} {A Z₀ : Opens S.X} (hZ : (opensMap S.i).obj Z₀ = ⊥) (W : ι → Opens S.X)
    (hW : ∀ k, W k ≤ A) (hcov : A ≤ Z₀ ⊔ ⨆ k, W k) (s : ∀ k, ToType (P.obj (op (W k))))
    (hs : ∀ k l, P.map (infLELeft (W k) (W l)).op (s k) = P.map (infLERight (W k) (W l)).op (s l)) :
    ∃! t : ToType (P.obj (op A)), ∀ k, P.map (homOfLE (hW k)).op t = s k := by
  let W' : Option ι → Opens S.X := fun j ↦ j.elim (Z₀ ⊓ A) W
  let s' : ∀ j, ToType (P.obj (op (W' j))) := fun
    | none => 0
    | some k => s k
  have hsub {V : Opens S.X} (hV : V ≤ Z₀) (x y : ToType (P.obj (op V))) : x = y :=
    eq_of_le_of_opensMap_eq_bot S hvan hZ hV x y
  have hle : ∀ j, W' j ≤ A := by
    rintro (_ | k)
    exacts [inf_le_right, hW k]
  have hcov' : A ≤ iSup W' := by
    rw [iSup_option]
    exact (le_inf hcov le_rfl).trans (by
      rw [inf_sup_right]
      exact sup_le_sup le_rfl inf_le_left)
  obtain ⟨t, ht, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨P, hP⟩ : TopCat.Sheaf _ _) W' A
    (fun j ↦ homOfLE (hle j)) hcov' s' (by
      rintro (_ | k) (_ | l)
      · exact hsub (inf_le_left.trans inf_le_left) _ _
      · exact hsub (inf_le_left.trans inf_le_left) _ _
      · exact hsub (inf_le_right.trans inf_le_left) _ _
      · exact hs k l)
  refine ⟨t, fun k ↦ ht (some k), fun y hy ↦ huniq y ?_⟩
  rintro (_ | k)
  exacts [hsub inf_le_left _ _, hy k]

/-- Let `P` be a sheaf on `X` that vanishes on the open subsets with empty preimage in `Z`. Then `V
↦ P(opensFunctor V)` is a sheaf on `Z`. -/
lemma isSheaf_opensFunctor_op_comp
    {P : TopCat.Presheaf AddCommGrpCat.{max u v} S.X.carrier} (hP : P.IsSheaf)
    (hvan : ∀ W : Opens S.X, (opensMap S.i).obj W = ⊥ → ∀ x : ToType (P.obj (op W)), x = 0) :
    TopCat.Presheaf.IsSheaf (X := S.Z.carrier) (S.opensFunctor.op ⋙ P) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  refine S.existsUnique_gluing_of_vanishing hP hvan (S.opensMap_opensFunctor_obj ⊥)
    (fun k ↦ S.opensFunctor.obj (U k)) (fun k ↦ (S.opensFunctor.map (leSupr U k)).le)
    (S.opensFunctor_obj_iSup_le U) sf fun k l ↦ ?_
  have h := congrArg (fun x ↦ P.map (eqToHom (congrArg op (S.opensFunctor_obj_inf (U k) (U l)))) x)
    (hsf k l)
  simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← P.map_comp, ← P.map_comp] at h
  exact (map_eq_map P _ _ _).trans (h.trans (map_eq_map P _ _ _))

/-- The restriction map of a presheaf of modules from `A` to `B` does not depend on the inclusion.
-/
private lemma pmMap_eq {T : TopCat.{u}} {R : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{max u v} R) {A B : (Opens T)ᵒᵖ} (f g : A ⟶ B) (x : N.obj A) :
    N.map f x = N.map g x :=
  N.congr_map_apply (Subsingleton.elim f g) x

/-- The restriction map of a presheaf of rings from `A` to `A` is the identity. -/
private lemma ringMap_eq_id {T : TopCat.{u}} (R : (Opens T)ᵒᵖ ⥤ RingCat.{u}) {A : (Opens T)ᵒᵖ}
    (f : A ⟶ A) (x : R.obj A) : R.map f x = x := by
  rw [Subsingleton.elim f (𝟙 A), R.map_id]; rfl

/-- The composition of restriction maps of a presheaf of rings from `A` to `B` to `A` is the
identity. -/
private lemma ringMap_comp_eq_self {T : TopCat.{u}} (R : (Opens T)ᵒᵖ ⥤ RingCat.{u})
    {A B : (Opens T)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ A) (x : R.obj A) : R.map g (R.map f x) = x := by
  rw [← ConcreteCategory.comp_apply, ← R.map_comp]
  exact ringMap_eq_id R _ x

/-- The restriction map of a presheaf of modules from `A` to `A` is the identity. -/
private lemma pmMap_id {T : TopCat.{u}} {R : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{max u v} R) {A : (Opens T)ᵒᵖ} (x : N.obj A) : N.map (𝟙 A) x = x := by
  rw [N.map_id]; rfl

/-- The composition of restriction maps of a presheaf of modules from `A` to `C` does not depend on
the open subset in between. -/
private lemma pmMap_comp_eq {T : TopCat.{u}} {R : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{max u v} R) {A B C D : (Opens T)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (x : N.obj A) : N.map g (N.map f x) = N.map g' (N.map f' x) := by
  rw [← N.map_comp_apply, ← N.map_comp_apply]
  exact pmMap_eq N _ _ x

/-- The composition of restriction maps of a presheaf of modules from `A` to `B` to `A` is the
identity. -/
private lemma pmMap_comp_eq_self {T : TopCat.{u}} {R : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
    (N : PresheafOfModules.{max u v} R) {A B : (Opens T)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ A) (x : N.obj A) :
    N.map g (N.map f x) = x := by
  rw [← N.map_comp_apply, pmMap_eq N _ (𝟙 _) x, pmMap_id N x]

/-- The morphism of presheaves of rings from `𝒪_Z` to `V ↦ (i_* 𝒪_Z)(opensFunctor V)`. -/
noncomputable def descendRingHom :
    (structureSheafRing S.Z).obj ⟶ S.opensFunctor.op ⋙ S.pushedRingSheaf.obj :=
  Functor.whiskerRight (NatTrans.op S.opensAdjunction.counit) (structureSheafRing S.Z).obj

/-- The morphism `descendRingHom` is a restriction map of `𝒪_Z`. -/
lemma descendRingHom_app (V : (Opens S.Z)ᵒᵖ) :
    S.descendRingHom.app V =
      (structureSheafRing S.Z).obj.map (S.opensAdjunction.counit.app V.unop).op :=
  rfl

/-- The restriction to `U` of the image under `descendRingHom` of a section `a` of `i_* 𝒪_Z` over
`U` is `a`. -/
lemma pushedRingSheaf_map_descendRingHom_app (U : Opens S.X)
    (a : S.pushedRingSheaf.obj.obj (op U)) :
    S.pushedRingSheaf.obj.map (S.opensAdjunction.unit.app U).op
        (S.descendRingHom.app (op ((opensMap S.i).obj U)) a) = a := by
  rw [descendRingHom_app]
  exact ringMap_comp_eq_self (structureSheafRing S.Z).obj _ _ a

/-- The restriction to `U` of the product of `y` with the image of `r` under `descendRingHom` is the
product of `r` and the restriction of `y`. -/
lemma descend_smul_aux (M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj) (U : Opens S.X)
    (r : S.pushedRingSheaf.obj.obj (op U))
    (y : M.obj (op (S.opensFunctor.obj ((opensMap S.i).obj U)))) :
    M.map (S.opensAdjunction.unit.app U).op
        (S.descendRingHom.app (op ((opensMap S.i).obj U)) r • y) =
      r • M.map (S.opensAdjunction.unit.app U).op y := by
  rw [PresheafOfModules.map_smul, S.pushedRingSheaf_map_descendRingHom_app U r]

/-- The pushforward of presheaves of modules from `Z` to `X`, with values in presheaves of `i_*
𝒪_Z`-modules. -/
noncomputable def pushPresheaf :
    PresheafOfModules.{max u v} (structureSheafRing S.Z).obj ⥤
      PresheafOfModules.{max u v} S.pushedRingSheaf.obj :=
  PresheafOfModules.pushforward₀ (opensMap S.i) (structureSheafRing S.Z).obj

/-- The functor that sends a presheaf of `i_* 𝒪_Z`-modules `M` to the presheaf `V ↦ M(opensFunctor
V)` of modules on `Z`. -/
noncomputable def descendPresheaf :
    PresheafOfModules.{max u v} S.pushedRingSheaf.obj ⥤
      PresheafOfModules.{max u v} (structureSheafRing S.Z).obj :=
  PresheafOfModules.pushforward S.descendRingHom

/-- The morphism `N ⟶ descendPresheaf M` given by a morphism `i_* N ⟶ M`. -/
noncomputable def descendHomEquivToFun
    {N : PresheafOfModules.{max u v} (structureSheafRing S.Z).obj}
    {M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj} (f : S.pushPresheaf.obj N ⟶ M) :
    N ⟶ S.descendPresheaf.obj M where
  app V := N.map (S.opensAdjunction.counit.app V.unop).op ≫
    (ModuleCat.restrictScalars (S.descendRingHom.app V).hom).map
      (f.app (op (S.opensFunctor.obj V.unop)))
  naturality {V V'} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have key : N.map (S.opensAdjunction.counit.app V'.unop).op (N.map g x) =
        (S.pushPresheaf.obj N).map (S.opensFunctor.map g.unop).op
          (N.map (S.opensAdjunction.counit.app V.unop).op x) := by
      change _ = N.map ((opensMap S.i).map (S.opensFunctor.map g.unop)).op _
      exact pmMap_comp_eq N _ _ _ _ x
    change f.app (op (S.opensFunctor.obj V'.unop))
      (N.map (S.opensAdjunction.counit.app V'.unop).op (N.map g x)) = _
    rw [key]
    exact PresheafOfModules.naturality_apply f (S.opensFunctor.map g.unop).op _

/-- The morphism `i_* N ⟶ M` given by a morphism `N ⟶ descendPresheaf M`. -/
noncomputable def descendHomEquivInvFun
    {N : PresheafOfModules.{max u v} (structureSheafRing S.Z).obj}
    {M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj} (g : N ⟶ S.descendPresheaf.obj M) :
    S.pushPresheaf.obj N ⟶ M :=
  PresheafOfModules.homMk
    { app := fun U ↦
        ((PresheafOfModules.toPresheaf (structureSheafRing S.Z).obj).map g).app
            (op ((opensMap S.i).obj U.unop)) ≫
          M.presheaf.map (S.opensAdjunction.unit.app U.unop).op
      naturality := by
        intro U U' k
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro n
        have hg := PresheafOfModules.naturality_apply g ((opensMap S.i).map k.unop).op n
        change M.map (S.opensAdjunction.unit.app U'.unop).op
            (g.app (op ((opensMap S.i).obj U'.unop))
              (N.map ((opensMap S.i).map k.unop).op n)) =
          M.map k (M.map (S.opensAdjunction.unit.app U.unop).op
            (g.app (op ((opensMap S.i).obj U.unop)) n))
        rw [hg]
        exact pmMap_comp_eq M _ _ _ _ _ }
    (by
      intro U r m
      let A : (Opens S.Z)ᵒᵖ := op ((opensMap S.i).obj U.unop)
      let r' : (structureSheafRing S.Z).obj.obj A := r
      let m' : N.obj A := m
      change M.map (S.opensAdjunction.unit.app U.unop).op (g.app A (r' • m')) =
        r • M.map (S.opensAdjunction.unit.app U.unop).op (g.app A m')
      rw [map_smul]
      exact S.descend_smul_aux M U.unop r (g.app A m'))

/-- The bijection between morphisms `i_* N ⟶ M` and morphisms `N ⟶ descendPresheaf M`. -/
noncomputable def descendHomEquiv (N : PresheafOfModules.{max u v} (structureSheafRing S.Z).obj)
    (M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj) :
    (S.pushPresheaf.obj N ⟶ M) ≃ (N ⟶ S.descendPresheaf.obj M) where
  toFun := S.descendHomEquivToFun
  invFun := S.descendHomEquivInvFun
  left_inv := fun f ↦ by
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
    have hn := PresheafOfModules.naturality_apply f (S.opensAdjunction.unit.app U.unop).op
      (N.map (S.opensAdjunction.counit.app ((opensMap S.i).obj U.unop)).op n)
    change M.map (S.opensAdjunction.unit.app U.unop).op
        (f.app (op ((opensMap S.i ⋙ S.opensFunctor).obj U.unop))
          (N.map (S.opensAdjunction.counit.app ((opensMap S.i).obj U.unop)).op n)) =
      f.app U n
    rw [← hn]
    change f.app U (N.map ((opensMap S.i).map (S.opensAdjunction.unit.app U.unop)).op
      (N.map (S.opensAdjunction.counit.app ((opensMap S.i).obj U.unop)).op n)) = _
    rw [pmMap_comp_eq_self N _ _ n]
  right_inv := fun g ↦ by
    refine PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have hg := PresheafOfModules.naturality_apply g
      (S.opensAdjunction.counit.app V.unop).op x
    change M.map (S.opensAdjunction.unit.app (S.opensFunctor.obj V.unop)).op
        (g.app (op ((S.opensFunctor ⋙ opensMap S.i).obj V.unop))
          (N.map (S.opensAdjunction.counit.app V.unop).op x)) = g.app V x
    rw [hg]
    exact pmMap_comp_eq_self M _ _ _

/-- The pushforward of presheaves of modules from `Z` to `X` is left adjoint to `descendPresheaf`.
-/
noncomputable def descendPresheafAdjunction : S.pushPresheaf ⊣ S.descendPresheaf :=
  Adjunction.mkOfHomEquiv
    { homEquiv := S.descendHomEquiv
      homEquiv_naturality_left_symm := by
        intro N' N M u g
        refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
        rfl
      homEquiv_naturality_right := by
        intro N M M' f v
        refine PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        rfl }

/-- The pushforward of sheaves of modules from `Z` to `X`, with values in sheaves of `i_*
𝒪_Z`-modules. -/
noncomputable def modulePushforwardPushedRing :
    SheafOfModules.{max u v} (structureSheafRing S.Z) ⥤
      SheafOfModules.{max u v} S.pushedRingSheaf where
  obj N :=
    { val := S.pushPresheaf.obj N.val
      isSheaf := ((((opensMap S.i).sheafPushforwardContinuous AddCommGrpCat.{max u v}
        (Opens.grothendieckTopology S.X.carrier)
        (Opens.grothendieckTopology S.Z.carrier))).obj ⟨_, N.isSheaf⟩).property }
  map f := { val := S.pushPresheaf.map f.val }

/-- The functor that sends a sheaf of `i_* 𝒪_Z`-modules `M` to the sheaf `V ↦ M(opensFunctor V)` of
modules on `Z`. -/
noncomputable def moduleDescend :
    SheafOfModules.{max u v} S.pushedRingSheaf ⥤
      SheafOfModules.{max u v} (structureSheafRing S.Z) where
  obj M :=
    { val := S.descendPresheaf.obj M.val
      isSheaf := S.isSheaf_opensFunctor_op_comp M.isSheaf
        fun W hW x ↦ S.eq_zero_of_opensMap_eq_bot M.val W hW x }
  map f := { val := S.descendPresheaf.map f.val }

/-- The pushforward to sheaves of `i_* 𝒪_Z`-modules is left adjoint to `moduleDescend`. -/
noncomputable def moduleDescendAdjunction :
    S.modulePushforwardPushedRing ⊣ S.moduleDescend :=
  Adjunction.restrictFullyFaithful S.descendPresheafAdjunction
    (SheafOfModules.fullyFaithfulForget (structureSheafRing S.Z))
    (SheafOfModules.fullyFaithfulForget S.pushedRingSheaf)
    (Iso.refl _) (Iso.refl _)

/-- The counit `i_*(descendPresheaf M) ⟶ M`, the restriction from `opensFunctor (i⁻¹(U))` to `U`. -/
noncomputable def descendCounitPresheaf (M : PresheafOfModules.{max u v} S.pushedRingSheaf.obj) :
    S.pushPresheaf.obj (S.descendPresheaf.obj M) ⟶ M :=
  S.descendHomEquivInvFun (𝟙 _)

/-- For a sheaf of `i_* 𝒪_Z`-modules `M`, the restriction from `opensFunctor (i⁻¹(U))` to `U` is
bijective. -/
lemma bijective_descendCounitPresheaf_app (M : SheafOfModules.{max u v} S.pushedRingSheaf)
    (U : (Opens S.X)ᵒᵖ) :
    Function.Bijective (ConcreteCategory.hom ((S.descendCounitPresheaf M.val).app U)) := by
  obtain ⟨U⟩ := U
  refine (Function.bijective_iff_existsUnique _).mpr fun m ↦ ?_
  obtain ⟨t, ht, huniq⟩ := S.existsUnique_gluing_of_vanishing (P := M.val.presheaf) M.isSheaf
    (fun W hW x ↦ S.eq_zero_of_opensMap_eq_bot M.val W hW x) S.opensMap_opensComplRange
    (A := S.opensFunctor.obj ((opensMap S.i).obj U)) (fun _ : PUnit ↦ U)
    (fun _ ↦ (S.opensAdjunction.unit.app U).le)
    ((S.opensFunctor_opensMap_le_sup U).trans (sup_le
      ((le_iSup (fun _ : PUnit ↦ U) PUnit.unit).trans le_sup_right)
      (inf_le_right.trans le_sup_left)))
    (fun _ ↦ m) (fun _ _ ↦
      congrArg (fun f ↦ ConcreteCategory.hom (M.val.presheaf.map f) m) (Subsingleton.elim _ _))
  exact ⟨t, ht PUnit.unit, fun y hy ↦ huniq y fun _ ↦ hy⟩

/-- For a sheaf of `i_* 𝒪_Z`-modules `M`, the isomorphism `i_*(descendPresheaf M) ≅ M`. -/
noncomputable def descendCounitIso (M : SheafOfModules.{max u v} S.pushedRingSheaf) :
    S.pushPresheaf.obj (S.descendPresheaf.obj M.val) ≅ M.val :=
  haveI : ∀ U, IsIso ((S.descendCounitPresheaf M.val).app U) := fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (S.bijective_descendCounitPresheaf_app M U)
  PresheafOfModules.isoMk (fun U ↦ asIso ((S.descendCounitPresheaf M.val).app U))
    (fun {_ _} f ↦ (S.descendCounitPresheaf M.val).naturality f)

/-- The pushforward after `moduleDescend` is the identity of sheaves of `i_* 𝒪_Z`-modules. -/
noncomputable def moduleDescendCompPushforwardIso :
    S.moduleDescend ⋙ S.modulePushforwardPushedRing ≅
      𝟭 (SheafOfModules.{max u v} S.pushedRingSheaf) :=
  NatIso.ofComponents
    (fun M ↦ (SheafOfModules.fullyFaithfulForget S.pushedRingSheaf).preimageIso
      (S.descendCounitIso M))
    fun {M M'} f ↦ by
      refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
      refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
      change M'.val.map (S.opensAdjunction.unit.app U.unop).op
          (f.val.app (op ((opensMap S.i ⋙ S.opensFunctor).obj U.unop)) n) =
        f.val.app (op ((𝟭 (Opens S.X)).obj U.unop))
          (M.val.map (S.opensAdjunction.unit.app U.unop).op n)
      exact (PresheafOfModules.naturality_apply f.val
        (S.opensAdjunction.unit.app U.unop).op n).symm

end ClosedQuotientMorphismOfRingedSpaces

end RingedSpaceModuleAdjunction
