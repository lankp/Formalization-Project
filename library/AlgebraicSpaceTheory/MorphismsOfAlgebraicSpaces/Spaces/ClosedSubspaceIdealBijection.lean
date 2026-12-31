/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealBijection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The ideal sheaf of a closed subspace

A closed subspace `Z` of an algebraic space `X` is determined by its ideal sheaf `𝓘_Z ⊆ 𝒪_X` on the
small étale site. An invariant ideal sheaf on a surjective étale chart of `X` defines a closed
subspace.

## Main definitions

* `AlgebraicGeometry.Space.definingIdealSheaf`: the ideal sheaf `𝓘_Z`.

## Main results

* `AlgebraicGeometry.Space.definingIdealSheaf_injective`: `Z ↦ 𝓘_Z` is injective.
* `AlgebraicGeometry.Space.definingIdealSheaf_antitone`,
  `AlgebraicGeometry.Space.le_of_definingIdealSheaf_le`: `Z ⊆ W` if and only if `𝓘_W ⊆ 𝓘_Z`.
* `AlgebraicGeometry.Space.structureSubmodule_ext_of_forall_isAffine`,
  `AlgebraicGeometry.Space.structureSubmodule_ext_of_forall_isAffine_hom`: an ideal sheaf of `𝒪_X`
  is determined by its sections over the affine étale charts, also over those above a fixed
  surjective chart.
* `AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isInvariantSubscheme`: an ideal sheaf
  which comes from an invariant ideal sheaf on a surjective chart is the ideal sheaf of a closed
  subspace.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- A global function which vanishes along `q` vanishes along `r ≫ q`. -/
theorem ker_appTop_le_comp {X Y Z : Scheme.{u}} (r : X ⟶ Y) (q : Y ⟶ Z) :
    RingHom.ker q.appTop.hom ≤ RingHom.ker (r ≫ q).appTop.hom := by
  intro a ha
  refine RingHom.mem_ker.mpr ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    RingHom.mem_ker.mp ha, map_zero]

/-- Two monomorphisms which define the same subobject have the same kernel on global functions. -/
theorem ker_appTop_eq_of_subobject_mk_eq {X Y Z : Scheme.{u}} (p : X ⟶ Z) (q : Y ⟶ Z)
    [Mono p] [Mono q] (h : Subobject.mk p = Subobject.mk q) :
    RingHom.ker p.appTop.hom = RingHom.ker q.appTop.hom := by
  refine le_antisymm ?_ ?_
  · rw [← Subobject.ofMkLEMk_comp (f := q) (g := p) h.ge]
    exact ker_appTop_le_comp _ _
  · rw [← Subobject.ofMkLEMk_comp (f := p) (g := q) h.le]
    exact ker_appTop_le_comp _ _

namespace Scheme.IdealSheafData

/-- The closed subscheme of an ideal sheaf pulls back to the closed subscheme of the inverse image
ideal sheaf. -/
theorem pullback_subobject_mk_subschemeι {U R : Scheme.{u}} (I : U.IdealSheafData)
    (g : R ⟶ U) :
    (Subobject.pullback g).obj (Subobject.mk I.subschemeι) =
      Subobject.mk (I.comap g).subschemeι := by
  have hh : (I.comapIso g).hom ≫ (Limits.pullbackSymmetry g I.subschemeι).hom ≫
      Limits.pullback.snd I.subschemeι g = (I.comap g).subschemeι := by
    calc (I.comapIso g).hom ≫ (Limits.pullbackSymmetry g I.subschemeι).hom ≫
          Limits.pullback.snd I.subschemeι g
        _ = (I.comapIso g).hom ≫ Limits.pullback.fst g I.subschemeι := by
          simp only [Limits.pullbackSymmetry_hom_comp_snd]
        _ = _ := comapIso_hom_fst I g
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback I.subschemeι g)]
  refine Subobject.mk_eq_mk_of_comm _ _
    (I.comapIso g ≪≫ Limits.pullbackSymmetry g I.subschemeι).symm ?_
  rw [← hh]
  simp

end Scheme.IdealSheafData

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A function on an étale chart lies in the ideal of `Z` if and only if its image in `i_*𝒪_Z` is
zero. -/
theorem mem_definingIdealAt_iff (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a : ToType ((structureRingSheaf B S hS X).obj.obj U)) :
    a ∈ definingIdealAt B S hS X Z U ↔
      ((structureSharp B S hS (ObjectProperty.homMk Z.1.ι :
        (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X)).hom.app U).hom a = 0 :=
  RingHom.mem_ker

/-- The ideals of a closed subspace are stable under restriction. -/
theorem definingIdealAt_map (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) {U V : (SmallEtale B S hS X.1)ᵒᵖ} (f : U ⟶ V)
    (a : ToType ((structureRingSheaf B S hS X).obj.obj U))
    (ha : a ∈ definingIdealAt B S hS X Z U) :
    ((structureRingSheaf B S hS X).obj.map f).hom a ∈ definingIdealAt B S hS X Z V := by
  rw [mem_definingIdealAt_iff] at ha ⊢
  exact (NatTrans.naturality_apply (structureSharp B S hS _).hom f a).trans (by rw [ha, map_zero])

/-- A function which lies in the ideal of a closed subspace along every arrow of a covering sieve
lies in the ideal. -/
theorem mem_definingIdealAt_of_sieve (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (s : ToType ((structureRingSheaf B S hS X).obj.obj U))
    (T : Sieve U.unop) (hT : T ∈ SmallEtale.topology B S hS X.1 U.unop)
    (h : ∀ (V : SmallEtale B S hS X.1) (m : V ⟶ U.unop), T m →
      ((structureRingSheaf B S hS X).obj.map m.op).hom s ∈
        definingIdealAt B S hS X Z (op V)) :
    s ∈ definingIdealAt B S hS X Z U := by
  refine (mem_definingIdealAt_iff B S hS X Z U s).2 ?_
  refine (structureRingSheafDirectImage B S hS (ObjectProperty.homMk Z.1.ι :
      (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X)).isSeparated
    U.unop T hT _ 0 ?_
  intro V m hm
  have key := (mem_definingIdealAt_iff B S hS X Z (op V) _).1 (h V m hm)
  replace key := (NatTrans.naturality_apply (structureSharp B S hS _).hom m.op s).symm.trans key
  exact key.trans (map_zero _).symm

/-- **Stacks 03MB.** The ideal sheaf `𝓘_Z ⊆ 𝒪_X` of a closed subspace `Z` of `X`, on the small étale
site of `X`. -/
noncomputable def definingIdealSheaf (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule where
  obj U := definingIdealAt B S hS X Z U
  map f a ha := definingIdealAt_map B S hS X Z f a ha
  isSheaf {U} s hs :=
    mem_definingIdealAt_of_sieve B S hS X Z U s _ hs fun _ _ hm ↦ hm

/-- The sections of `𝓘_Z` over an étale chart are the ideal of `Z` at the chart. -/
theorem definingIdealSheaf_obj (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    (definingIdealSheaf B S hS X Z).obj U = definingIdealAt B S hS X Z U :=
  rfl

/-- If `Z ⊆ W`, then `𝓘_W ⊆ 𝓘_Z`. -/
theorem definingIdealSheaf_antitone (X : AlgebraicSpaces B S hS)
    (Z W : ClosedSubspaces B S hS X.1) (hZW : Z.1 ≤ W.1) :
    definingIdealSheaf B S hS X W ≤ definingIdealSheaf B S hS X Z :=
  fun U ↦ definingIdealAt_antitone B S hS X Z W hZW U.unop

/-- The restriction of a point `x` of `X` to its base change along an étale chart `f` is the image
under `f` of the projection to the chart. -/
private theorem map_snd_eq_app_fst' (X : AlgebraicSpaces B S hS) {UX : BigFppfOver B S hS}
    {f : yoneda.obj UX ⟶ X.1}
    (hfE : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f)
    {T : (BigFppfOver B S hS)ᵒᵖ} (x : X.1.obj T) (τ : yoneda.obj T.unop ⟶ X.1)
    (hτ : τ = yonedaEquiv.symm x) :
    X.1.map (hfE.rep.snd τ).op x = f.app (op (hfE.rep.pullback τ)) (hfE.rep.fst' τ) := by
  have hw : yoneda.map (hfE.rep.fst' τ) ≫ f = yoneda.map (hfE.rep.snd τ) ≫ τ := by
    rw [hfE.rep.map_fst' τ]
    exact hfE.rep.w τ
  rw [← yonedaEquiv_yoneda_map_comp B S hS f (hfE.rep.fst' τ), hw, ← yonedaEquiv_naturality, hτ,
    Equiv.apply_symm_apply]

/-- **Stacks 03MB**, injectivity. If the ideal of `W` lies in the ideal of `Z` at every affine étale
chart of `X`, then `Z ⊆ W`. -/
theorem le_of_forall_definingIdealAt_le (X : AlgebraicSpaces B S hS)
    (Z W : ClosedSubspaces B S hS X.1)
    (h : ∀ U : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) →
      definingIdealAt B S hS X W (op U) ≤ definingIdealAt B S hS X Z (op U)) :
    Z.1 ≤ W.1 := by
  intro T x hx
  obtain ⟨UX, f, I, Ya, j, e, hfS, hfE, haff, hcompat, -, hietale, -⟩ :=
    X.2.exists_affine_coproduct_atlas
  obtain ⟨hjoi, hjcov, -⟩ := isOpenImmersion_cover_disjoint_of_iso_sigma e hcompat
  set τ : yoneda.obj T.unop ⟶ X.1 := yonedaEquiv.symm x with hτ
  refine mem_obj_of_surjective_etale B S hS X.2.isSheaf W.1 W.2.1.isSheaf
    (hfE.rep.snd τ) (hfS.property_snd τ) (hfE.property_snd τ) _ ?_
  refine mem_obj_of_sieve_le B S hS X.2.isSheaf W.1 W.2.1.isSheaf _ _
    ((BigFppfOver.topology B S hS).pullback_stable (hfE.rep.fst' τ)
      (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS j hjoi hjcov)) ?_
  rintro V m ⟨_, ψ, _, ⟨i⟩, hψ⟩
  let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (yoneda.map (j i) ≫ f), hietale i⟩
  have hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := haff i
  have hpoint : X.1.map m.op (X.1.map (hfE.rep.snd τ).op x) = U.1.hom.app (op V) ψ := by
    rw [map_snd_eq_app_fst' B S hS X hfE x τ hτ, ← NatTrans.naturality_apply]
    change f.app (op V) (m ≫ hfE.rep.fst' τ) = _
    rw [← hψ]
    exact (NatTrans.comp_app_apply (yoneda.map (j i)) f (op V) ψ).symm
  rw [hpoint, mem_obj_iff_definingIdealAt_le (hS := hS)]
  refine (h U hU).trans ?_
  rw [← mem_obj_iff_definingIdealAt_le (hS := hS), ← hpoint]
  exact Z.1.map m.op (Z.1.map (hfE.rep.snd τ).op hx)

/-- **Stacks 03MB.** If `𝓘_W ⊆ 𝓘_Z`, then `Z ⊆ W`. -/
theorem le_of_definingIdealSheaf_le (X : AlgebraicSpaces B S hS)
    (Z W : ClosedSubspaces B S hS X.1)
    (h : definingIdealSheaf B S hS X W ≤ definingIdealSheaf B S hS X Z) :
    Z.1 ≤ W.1 :=
  le_of_forall_definingIdealAt_le B S hS X Z W fun U _ ↦ h (op U)

/-- **Stacks 03MB**, injectivity. The map `Z ↦ 𝓘_Z` is injective. -/
theorem definingIdealSheaf_injective (X : AlgebraicSpaces B S hS) :
    Function.Injective (definingIdealSheaf B S hS X) := fun Z W hZW ↦
  Subtype.ext (le_antisymm
    (le_of_definingIdealSheaf_le B S hS X Z W hZW.ge)
    (le_of_definingIdealSheaf_le B S hS X W Z hZW.le))

/-- A section of `𝒪_X` whose restriction along `a` lies in `N` restricts into `N` along `l ≫ a`. -/
private theorem unit_map_comp_mem_submodule (X : AlgebraicSpaces B S hS)
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {V Y A : SmallEtale B S hS X.1} (s : ToType ((structureRingSheaf B S hS X).obj.obj (op V)))
    (a : A ⟶ V) (l : Y ⟶ A)
    (h : (SheafOfModules.unit (structureRingSheaf B S hS X)).val.map a.op s ∈ N.obj (op A)) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).val.map (l ≫ a).op s ∈ N.obj (op Y) :=
  N.map (X := op A) (Y := op Y) l.op h

/-- An inclusion of ideal sheaves of `𝒪_X` may be checked on the affine étale charts. -/
theorem structureSubmodule_le_of_forall_isAffine (X : AlgebraicSpaces B S hS)
    (N₁ N₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      N₁.obj (op A) ≤ N₂.obj (op A)) :
    N₁ ≤ N₂ := by
  have : (AffineEtale.inclusion B S hS X.1).IsCoverDense
      (SmallEtale.topology B S hS X.1) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS X.1 X.2).2.isCoverDense'
  intro W s hs
  refine N₂.isSheaf s ((SmallEtale.topology B S hS X.1).superset_covering ?_
    ((AffineEtale.inclusion B S hS X.1).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS X.1) W.unop))
  rintro Y f ⟨A, l, m, ⟨rfl⟩⟩
  exact unit_map_comp_mem_submodule B S hS X N₂ s m l (h _ A.property (N₁.map m.op hs))

/-- Two ideal sheaves of `𝒪_X` which agree on the affine étale charts are equal. -/
theorem structureSubmodule_ext_of_forall_isAffine (X : AlgebraicSpaces B S hS)
    (N₁ N₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      N₁.obj (op A) = N₂.obj (op A)) :
    N₁ = N₂ :=
  le_antisymm
    (structureSubmodule_le_of_forall_isAffine B S hS X N₁ N₂ fun A hA ↦ (h A hA).le)
    (structureSubmodule_le_of_forall_isAffine B S hS X N₂ N₁ fun A hA ↦ (h A hA).ge)

/-- Let `Uc` be a surjective étale chart of `X`. An inclusion of ideal sheaves of `𝒪_X` may be
checked on the affine étale charts over `Uc`. -/
theorem structureSubmodule_le_of_forall_isAffine_hom (X : AlgebraicSpaces B S hS)
    (Uc : SmallEtale B S hS X.1) (hsurj : IsSurjective B S hS Uc.1.hom)
    (N₁ N₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      (A ⟶ Uc) → N₁.obj (op A) ≤ N₂.obj (op A)) :
    N₁ ≤ N₂ := by
  have : (AffineEtale.inclusion B S hS X.1).IsCoverDense
      (SmallEtale.topology B S hS X.1) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS X.1 X.2).2.isCoverDense'
  intro W s hs
  refine N₂.isSheaf s ((SmallEtale.topology B S hS X.1).transitive
    (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 Uc hsurj W.unop) _ ?_)
  rintro Y f ⟨i, ⟨m⟩⟩
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    ((AffineEtale.inclusion B S hS X.1).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS X.1) Y)
  rintro Z g ⟨A, l, k, ⟨rfl⟩⟩
  change _ ∈ N₂.obj (op Z)
  rw [Category.assoc]
  exact unit_map_comp_mem_submodule B S hS X N₂ s (k ≫ f) l
    (h _ A.property (k ≫ m) (N₁.map (k ≫ f).op hs))

/-- Let `Uc` be a surjective étale chart of `X`. Two ideal sheaves of `𝒪_X` which agree on the
affine étale charts over `Uc` are equal. -/
theorem structureSubmodule_ext_of_forall_isAffine_hom (X : AlgebraicSpaces B S hS)
    (Uc : SmallEtale B S hS X.1) (hsurj : IsSurjective B S hS Uc.1.hom)
    (N₁ N₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      (A ⟶ Uc) → N₁.obj (op A) = N₂.obj (op A)) :
    N₁ = N₂ :=
  le_antisymm
    (structureSubmodule_le_of_forall_isAffine_hom B S hS X Uc hsurj N₁ N₂
      fun A hA m ↦ (h A hA m).le)
    (structureSubmodule_le_of_forall_isAffine_hom B S hS X Uc hsurj N₂ N₁
      fun A hA m ↦ (h A hA m).ge)

/-- The arrow of the subobject defined by an ideal sheaf is a closed immersion. -/
private theorem isClosedImmersion_mk_subschemeι_arrow {U : Scheme.{u}} (I : U.IdealSheafData) :
    _root_.AlgebraicGeometry.IsClosedImmersion (Subobject.mk I.subschemeι).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- The points of the inverse image of a subscheme are the preimage of its points. -/
theorem subschemePoints_pullback {U A : BigFppfOver B S hS} (g : A ⟶ U)
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)) :
    subschemePoints B S hS
        ((Subobject.pullback ((BigFppfOver.toScheme B S hS).map g)).obj Z) =
      (subschemePoints B S hS Z).preimage (yoneda.map g) := by
  refine le_antisymm (fun T f hf ↦ ?_) (fun T f hf ↦ ?_)
  · have h := (mem_subschemePoints_iff B S hS (Z := (Subobject.pullback
      ((BigFppfOver.toScheme B S hS).map g)).obj Z) f).1 hf
    rw [Limits.pullback_factors_iff, ← Functor.map_comp] at h
    exact (mem_subschemePoints_iff B S hS (Z := Z) (f ≫ g)).2 h
  · have h := (mem_subschemePoints_iff B S hS (Z := Z) (f ≫ g)).1 hf
    refine (mem_subschemePoints_iff B S hS _).2 ?_
    rw [Limits.pullback_factors_iff, ← Functor.map_comp]
    exact h

section Chart

variable (X : AlgebraicSpaces B S hS) {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X.1}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData)

include hs he in
/-- **Stacks 03I2**, for closed immersions. An invariant ideal sheaf on a surjective étale chart of
`X` defines a closed subspace of `X`. -/
theorem isClosedSubspace_invariantSubspace_subschemeι
    (hinv : IsInvariantSubscheme B S hS hs (Subobject.mk J.subschemeι)) :
    IsClosedSubspace B S hS (invariantSubspace B S hS φ (Subobject.mk J.subschemeι)) := by
  have hci := isClosedImmersion_mk_subschemeι_arrow J
  exact isAlgebraicSpace_and_presheaf_invariantSubspace B S hS hs he
    (isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS) X.2 _
    inferInstance hci hinv

include hs he in
/-- Let `J` be an invariant ideal sheaf on a surjective étale chart of `X`. At a chart `A` over the
given one, the ideal of the closed subspace of `J` consists of the functions which vanish on the
closed subscheme of the inverse image of `J`. -/
theorem definingIdealAt_invariantSubspace_subschemeι
    (hinv : IsInvariantSubscheme B S hS hs (Subobject.mk J.subschemeι))
    (hZ : IsClosedSubspace B S hS
      (invariantSubspace B S hS φ (Subobject.mk J.subschemeι)))
    (A : SmallEtale B S hS X.1)
    (m : A ⟶ (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1)) :
    definingIdealAt B S hS X
        ⟨invariantSubspace B S hS φ (Subobject.mk J.subschemeι), hZ⟩ (op A) =
      RingHom.ker ((J.comap ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map m))).subschemeι.appTop).hom := by
  have hw : yoneda.map ((SmallEtale.toOver B S hS X.1).map m) ≫ φ = A.1.hom :=
    CostructuredArrow.w m.1
  let p := (BigFppfOver.toScheme B S hS).map (hZ.2.rep.snd A.1.hom)
  have hp : _root_.AlgebraicGeometry.IsClosedImmersion p := hZ.2.property_snd A.1.hom
  have hp' : _root_.AlgebraicGeometry.IsImmersion (Subobject.mk p).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk p]
    infer_instance
  have hJ := isClosedImmersion_mk_subschemeι_arrow (J.comap ((BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS X.1).map m)))
  rw [definingIdealAt_eq_ker, Scheme.Γ_map_op]
  refine ker_appTop_eq_of_subobject_mk_eq _ _
    (subschemePoints_injective B S hS hp' inferInstance ?_)
  rw [subschemePoints_eq_range B S hS _ (Subobject.underlyingIso p).symm
      (Subobject.underlyingIso_arrow p),
    range_yoneda_snd_eq_preimage B S hS A.1.hom hZ.2.rep, ← hw, Subfunctor.preimage_comp,
    preimage_invariantSubspace B S hS hs _ hinv,
    ← Scheme.IdealSheafData.pullback_subobject_mk_subschemeι, subschemePoints_pullback]

include hs he in
/-- Let `J` be an invariant ideal sheaf on a surjective étale chart `U` of `X`. If the sections of
`I ⊆ 𝒪_X` over every affine étale chart over `U` are the functions which vanish on the closed
subscheme of the inverse image of `J`, then `I` is the ideal sheaf of a closed subspace of `X`. -/
theorem exists_definingIdealSheaf_eq_of_isInvariantSubscheme
    (hinv : IsInvariantSubscheme B S hS hs (Subobject.mk J.subschemeι))
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hmatch : ∀ (A : SmallEtale B S hS X.1),
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      ∀ m : A ⟶ (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1),
      RingHom.ker ((J.comap ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map m))).subschemeι.appTop).hom = I.obj (op A)) :
    ∃ Z : ClosedSubspaces B S hS X.1, definingIdealSheaf B S hS X Z = I := by
  have hZ := isClosedSubspace_invariantSubspace_subschemeι B S hS X hs he J hinv
  refine ⟨⟨invariantSubspace B S hS φ (Subobject.mk J.subschemeι), hZ⟩, ?_⟩
  refine structureSubmodule_ext_of_forall_isAffine_hom B S hS X
    (⟨CostructuredArrow.mk φ, he⟩ : SmallEtale B S hS X.1)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U φ).1 hs) _ I
    fun A hA m ↦ ?_
  exact (definingIdealAt_invariantSubspace_subschemeι B S hS X hs he J hinv hZ A m).trans
    (hmatch A hA m)

end Chart

end Space

end AlgebraicGeometry

end
