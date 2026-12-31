/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZeroScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp

/-!
# Intersections and unions of closed subspaces

## Main definitions

* `AlgebraicGeometry.Space.ClosedSubspaces`: the closed subspaces of an algebraic space, ordered by
  inclusion.
* `AlgebraicGeometry.Space.schemeTheoreticIntersection`: the scheme-theoretic intersection of two
  closed subspaces.
* `AlgebraicGeometry.Space.schemeTheoreticUnion`: their scheme-theoretic union, the smallest closed
  subspace that contains both.
* `AlgebraicGeometry.Space.definingIdealAt`: the ideal of a closed subspace on an object of the
  small étale site.

## Main results

* `AlgebraicGeometry.Space.mem_obj_iff_exists_comp`: the sections of a subfunctor, on a represented
  base change.
* `AlgebraicGeometry.Space.isClosedSubspace_sInf`: an intersection of closed subspaces is a closed
  subspace.

## Implementation notes

The Stacks Project defines the intersection and the union by the sum and the intersection of the
ideal sheaves. Here they are infima in the lattice of subfunctors.

## References

* [Stacks Project, Tag 0CYZ](https://stacks.math.columbia.edu/tag/0CYZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

section Intersections

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Membership in a subfunctor and represented base changes -/

/-- Let `b` represent the base change of a subfunctor `Z ⊆ F` along `g : h_a ⟶ F`. The section of
`F` that a morphism `h : U ⟶ a` defines lies in `Z` if and only if `h` factors through `b`. -/
theorem mem_obj_iff_exists_comp (Z : Subfunctor F) {a b : BigFppfOver B S hS}
    {g : yoneda.obj a ⟶ F} {fst : yoneda.obj b ⟶ Z.toFunctor} {snd : b ⟶ a}
    (sq : IsPullback fst (yoneda.map snd) Z.ι g)
    (U : (BigFppfOver B S hS)ᵒᵖ) (h : U.unop ⟶ a) :
    g.app U h ∈ Z.obj U ↔ ∃ ψ : U.unop ⟶ b, ψ ≫ snd = h := by
  have hy : yonedaEquiv (yoneda.map h ≫ g) = g.app U h := by
    simp [yonedaEquiv]
  rw [← hy, Subfunctor.mem_obj_iff_exists]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨yoneda.preimage (sq.lift χ (yoneda.map h) hχ), ?_⟩
    apply Functor.map_injective (yoneda (C := BigFppfOver B S hS))
    rw [Functor.map_comp, Functor.map_preimage]
    exact sq.lift_snd _ _ _
  · rintro ⟨ψ, rfl⟩
    exact ⟨yoneda.map ψ ≫ fst, by
      rw [Category.assoc, sq.w, ← Category.assoc, ← Functor.map_comp]⟩

/-! ### Intersections of closed subspaces -/

/-- A section lies in an intersection of subfunctors if and only if it lies in each of them. -/
private lemma mem_sInf_obj (𝒮 : Set (Subfunctor F)) (U : (BigFppfOver B S hS)ᵒᵖ)
    (x : F.obj U) : x ∈ (sInf 𝒮).obj U ↔ ∀ Z ∈ 𝒮, x ∈ Z.obj U := by
  rw [Subfunctor.sInf_obj, Set.sInf_eq_sInter, Set.mem_sInter]
  refine ⟨fun hx Z hZ ↦ hx _ ⟨Z, hZ, rfl⟩, ?_⟩
  rintro hx _ ⟨Z, hZ, rfl⟩
  exact hx Z hZ

/-- An intersection of subsheaves of a sheaf is a sheaf. -/
theorem isSheaf_sInf_toFunctor (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (𝒮 : Set (Subfunctor F))
    (h : ∀ Z ∈ 𝒮, Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z.toFunctor) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (sInf 𝒮).toFunctor := by
  have hF' := (isSheaf_iff_isSheaf_of_type _ _).1 hF
  rw [isSheaf_iff_isSheaf_of_type, Subfunctor.isSheaf_iff _ hF']
  intro U s hs
  refine (mem_sInf_obj B S hS 𝒮 U s).2 fun Z hZ ↦ ?_
  refine (Subfunctor.isSheaf_iff Z hF').1 ((isSheaf_iff_isSheaf_of_type _ _).1 (h Z hZ)) U s ?_
  refine (BigFppfOver.topology B S hS).superset_covering ?_ hs
  intro V i hi
  exact (mem_sInf_obj B S hS 𝒮 (op V) _).1 hi Z hZ

/-- Let `s : b ⟶ a` be a monomorphism. A morphism `t : T ⟶ h_a` whose values factor through `s`
factors through `h_b ⟶ h_a`. -/
private theorem exists_comp_yoneda_map_eq {a b : BigFppfOver B S hS} (s : b ⟶ a) [Mono s]
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : T ⟶ yoneda.obj a)
    (h : ∀ (U : (BigFppfOver B S hS)ᵒᵖ) (x : T.obj U), ∃ ψ : U.unop ⟶ b, ψ ≫ s = t.app U x) :
    ∃ m : T ⟶ yoneda.obj b, m ≫ yoneda.map s = t := by
  choose m hm using h
  refine ⟨{ app := fun U ↦ ↾(m U), naturality := fun U U' k ↦ ?_ }, ?_⟩
  · ext x
    change m U' (T.map k x) = k.unop ≫ m U x
    rw [← cancel_mono s, Category.assoc, hm, hm]
    exact ConcreteCategory.congr_hom (t.naturality k) x
  · ext U x
    exact hm U x

/-- Let `s : b ⟶ a` be a monomorphism and `g : h_a ⟶ F`. If the section of `F` that a morphism `t :
U ⟶ a` defines lies in the subfunctor `Z` exactly when `t` factors through `s`, then `b` represents
the base change of `Z` along `g`. -/
private theorem exists_isPullback_ι_of_mem_iff (Z : Subfunctor F) {a b : BigFppfOver B S hS}
    (g : yoneda.obj a ⟶ F) (s : b ⟶ a) [Mono s]
    (h : ∀ (U : (BigFppfOver B S hS)ᵒᵖ) (t : U.unop ⟶ a),
      g.app U t ∈ Z.obj U ↔ ∃ ψ : U.unop ⟶ b, ψ ≫ s = t) :
    ∃ p : yoneda.obj b ⟶ Z.toFunctor, IsPullback p (yoneda.map s) Z.ι g := by
  have hrange : Subfunctor.range (yoneda.map s ≫ g) ≤ Z := by
    rintro U _ ⟨k, rfl⟩
    exact (h U (k ≫ s)).2 ⟨k, rfl⟩
  have hw : Subfunctor.lift (yoneda.map s ≫ g) hrange ≫ Z.ι = yoneda.map s ≫ g :=
    Subfunctor.lift_ι _ _
  have key (c : PullbackCone Z.ι g) : ∃ m : c.pt ⟶ yoneda.obj b, m ≫ yoneda.map s = c.snd := by
    refine exists_comp_yoneda_map_eq B S hS s c.snd fun U x ↦ (h U _).1 ?_
    have hx : (c.fst.app U x : F.obj U) = g.app U (c.snd.app U x) :=
      congrFun (congrArg (fun φ ↦ (ConcreteCategory.hom φ : _ → _))
        (congrArg (fun k ↦ NatTrans.app k U) c.condition)) x
    exact hx ▸ (c.fst.app U x).2
  refine ⟨_, IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun c ↦ (key c).choose)
    (fun c ↦ ?_) (fun c ↦ (key c).choose_spec) (fun c m _ hm ↦ ?_))⟩
  · rw [← cancel_mono Z.ι, Category.assoc, hw, ← Category.assoc, (key c).choose_spec, c.condition]
  · rw [← cancel_mono (yoneda.map s), hm, (key c).choose_spec]

/-- The inclusion of an intersection of closed subspaces is a closed immersion. -/
theorem isClosedImmersion_ι_sInf (𝒮 : Set (Subfunctor F))
    (h : ∀ Z ∈ 𝒮, IsClosedImmersion B S hS Z.ι) :
    IsClosedImmersion B S hS (sInf 𝒮).ι := by
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  apply MorphismProperty.relative.of_exists
  intro a g
  choose Zb sn fs hpb using fun i : ↥𝒮 ↦ (h i.1 i.2).rep g
  have hci : ∀ i, _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (sn i)) := fun i ↦
    (h i.1 i.2).property g (fs i) (sn i) (hpb i)
  obtain ⟨b, snb, hsnb, hpex, hlift⟩ := exists_siteClosedInter B S hS a Zb sn hci
  have := hsnb
  have hmono : Mono snb :=
    (BigFppfOver.toScheme B S hS).mono_of_mono_map (f := snb) inferInstance
  have hmem (U : (BigFppfOver B S hS)ᵒᵖ) (t : U.unop ⟶ a) :
      g.app U t ∈ (sInf 𝒮).obj U ↔ ∃ ψ : U.unop ⟶ b, ψ ≫ snb = t := by
    refine ⟨fun hmem ↦ hlift U.unop t fun i ↦ (mem_obj_iff_exists_comp B S hS i.1 (hpb i) U t).1
      ((mem_sInf_obj B S hS 𝒮 U _).1 hmem i.1 i.2), ?_⟩
    rintro ⟨ψ, rfl⟩
    refine (mem_sInf_obj B S hS 𝒮 U _).2 fun Z hZ ↦ ?_
    obtain ⟨q, hq⟩ := hpex ⟨Z, hZ⟩
    exact (mem_obj_iff_exists_comp B S hS Z (hpb ⟨Z, hZ⟩) U _).2
      ⟨ψ ≫ q, by rw [Category.assoc, hq]⟩
  obtain ⟨p, hp⟩ := exists_isPullback_ι_of_mem_iff B S hS (sInf 𝒮) g snb hmem
  exact ⟨b, p, snb, hp, hsnb⟩

/-- An intersection of closed subspaces is a closed subspace. -/
theorem isClosedSubspace_sInf (hF : IsAlgebraicSpace B S hS F) (𝒮 : Set (Subfunctor F))
    (h : ∀ Z ∈ 𝒮, IsClosedSubspace B S hS Z) :
    IsClosedSubspace B S hS (sInf 𝒮) :=
  have hci : IsClosedImmersion B S hS (sInf 𝒮).ι :=
    isClosedImmersion_ι_sInf B S hS 𝒮 fun Z hZ ↦ (h Z hZ).2
  ⟨isAlgebraicSpace_of_relativelyRepresentable B S hS _ hci.rep hF, hci⟩

end Intersections

/-! ### Closed subspaces and their ideals -/

section ClosedSubspaces

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The closed subspaces of an algebraic space, as subfunctors. -/
abbrev ClosedSubspaces :=
  {Z : Subfunctor F // IsClosedSubspace B S hS Z}

/-- The intersection of two closed subspaces is a closed subspace. -/
theorem inf_isClosedSubspace (hF : IsAlgebraicSpace B S hS F)
    (Z Y : ClosedSubspaces B S hS F) :
    IsClosedSubspace B S hS (Z.1 ⊓ Y.1) := by
  rw [← sInf_pair]
  refine isClosedSubspace_sInf B S hS hF _ ?_
  rintro W (rfl | rfl)
  exacts [Z.2, Y.2]

/-- **Stacks 0CYZ.** The scheme-theoretic intersection of two closed subspaces. -/
@[stacks 0CYZ "scheme-theoretic intersection"]
def schemeTheoreticIntersection (hF : IsAlgebraicSpace B S hS F)
    (Z Y : ClosedSubspaces B S hS F) :
    ClosedSubspaces B S hS F :=
  ⟨Z.1 ⊓ Y.1, inf_isClosedSubspace B S hS F hF Z Y⟩

/-- The smallest closed subspace that contains `Z` and `Y`, as a subfunctor. -/
def unionSubfunctor (Z Y : ClosedSubspaces B S hS F) : Subfunctor F :=
  sInf {W : Subfunctor F |
    IsClosedSubspace B S hS W ∧ Z.1 ≤ W ∧ Y.1 ≤ W}

/-- The smallest closed subspace that contains `Z` and `Y` is a closed subspace. -/
theorem unionSubfunctor_isClosedSubspace (hF : IsAlgebraicSpace B S hS F)
    (Z Y : ClosedSubspaces B S hS F) :
    IsClosedSubspace B S hS (unionSubfunctor B S hS F Z Y) :=
  isClosedSubspace_sInf B S hS hF _ fun _ hW ↦ hW.1

/-- **Stacks 0CYZ.** The scheme-theoretic union of two closed subspaces. -/
@[stacks 0CYZ "scheme-theoretic union"]
def schemeTheoreticUnion (hF : IsAlgebraicSpace B S hS F)
    (Z Y : ClosedSubspaces B S hS F) :
    ClosedSubspaces B S hS F :=
  ⟨unionSubfunctor B S hS F Z Y,
    unionSubfunctor_isClosedSubspace B S hS F hF Z Y⟩

end ClosedSubspaces

section DefiningIdeal

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The ideal of a closed subspace on an object of the small étale site: the kernel of the structure
map of its inclusion. -/
noncomputable def definingIdealAt (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : (SmallEtale B S hS X.1)ᵒᵖ) :=
  let W : AlgebraicSpaces B S hS := ⟨Z.1.toFunctor, Z.2.1⟩
  let i : W ⟶ X := ObjectProperty.homMk Z.1.ι
  RingHom.ker ((structureSharp B S hS i).hom.app U).hom

end DefiningIdeal

end Space

end AlgebraicGeometry

end
