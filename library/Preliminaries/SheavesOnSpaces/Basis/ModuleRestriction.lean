/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Basis/ModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The restriction of a sheaf of modules to a basis

Let `B` be a basis of a space `X` and `𝒪` a sheaf of rings on `X`.

## Main definitions

* `DCAG.BasisRestriction.basisGrothendieckTopology`: the topology on the category of the members
  of `B`.
* `DCAG.BasisRestriction.restrictModuleSheaf`: the restriction of sheaves of modules to `B`.
* `DCAG.BasisRestriction.homOfRestrict`: the morphism `M ⟶ N` given by a morphism of the
  restrictions.

## Implementation notes

`TopCat.Sheaf`, `PresheafOfModules.presheaf` and `SheafOfModules.toSheaf` are made reducible here:
the category of sheaves of modules and the sections of a module are found only by unfolding them.

## References

* [Stacks Project, Tag 009U](https://stacks.math.columbia.edu/tag/009U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace DCAG.BasisRestriction

universe u w

attribute [local instance_reducible] TopCat.Sheaf
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf

variable {X : TopCat.{u}}

/-- The category of the members of `B`. It is an abbreviation, so that it has the instances of
`ObjectProperty.FullSubcategory`. -/
abbrev BasisCat (B : Set (Opens X)) : Type _ :=
  ObjectProperty.FullSubcategory ((· ∈ B) : Opens X → Prop)

/-- The inclusion of the members of `B` in the open subsets of `X`. It is an abbreviation, so that
it has the instances of `ObjectProperty.ι`. -/
abbrev basisInclusion (B : Set (Opens X)) : BasisCat B ⥤ Opens X :=
  ObjectProperty.ι _

/-- For a basis `B`, the inclusion of its members in the open subsets is locally cover dense. -/
lemma locallyCoverDense_of_isBasis {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).LocallyCoverDense (Opens.grothendieckTopology X) := by
  refine ⟨fun V T x hx ↦ ?_⟩
  obtain ⟨W, f, hf, hxW⟩ := T.property x hx
  obtain ⟨_, ⟨U', hU'B, rfl⟩, hxU', hU'W⟩ := hB.exists_subset_of_mem_open hxW W.2
  have hU'V : (U' : Opens X) ≤ (basisInclusion B).obj V := le_trans hU'W (leOfHom f)
  let g : (⟨U', hU'B⟩ : BasisCat B) ⟶ V := ObjectProperty.homMk (homOfLE hU'V)
  have hg_in_pullback : (Sieve.functorPullback (basisInclusion B) T.val).arrows g := by
    rw [Sieve.functorPullback_apply, Presieve.functorPullback_mem,
      show (basisInclusion B).map g = homOfLE hU'W ≫ f from Subsingleton.elim _ _]
    exact T.val.downward_closed hf (homOfLE hU'W)
  exact ⟨_, (basisInclusion B).map g, Sieve.image_mem_functorPushforward _ _ hg_in_pullback, hxU'⟩

/-- The topology on the category of the members of a basis, induced from the open subsets. -/
noncomputable def basisGrothendieckTopology {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    GrothendieckTopology (BasisCat B) :=
  letI : (basisInclusion B).LocallyCoverDense (Opens.grothendieckTopology X) :=
    locallyCoverDense_of_isBasis hB
  (basisInclusion B).inducedTopology (Opens.grothendieckTopology X)

/-- For a basis `B`, the inclusion of its members in the open subsets is cover dense. -/
lemma basisInclusion_isCoverDense {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsCoverDense (Opens.grothendieckTopology X) := by
  refine ⟨fun U x hx ↦ ?_⟩
  obtain ⟨_, ⟨W, hWB, rfl⟩, hxW, hWU⟩ := hB.exists_subset_of_mem_open hx U.2
  exact ⟨W, homOfLE hWU, ⟨⟨⟨W, hWB⟩, 𝟙 _, homOfLE hWU, by simp⟩⟩, hxW⟩

/-- For a basis `B`, the inclusion of its members in the open subsets is continuous. -/
instance basisInclusion_isContinuous {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsContinuous
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X) := by
  unfold basisGrothendieckTopology
  infer_instance

/-- The restriction of a sheaf of rings to a basis. -/
noncomputable def restrictRingSheafToBasis {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) : Sheaf (basisGrothendieckTopology hB) RingCat :=
  ((basisInclusion B).sheafPushforwardContinuous RingCat
    (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).obj 𝒪

/-- The category of sheaves of modules over the restriction of `𝒪` to a basis. It is an
abbreviation, so that it has the instances of `SheafOfModules`. -/
abbrev ModuleSheafOnBasis {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) : Type _ :=
  SheafOfModules.{max u w} (restrictRingSheafToBasis hB 𝒪)

/-- The restriction of sheaves of modules to a basis. -/
@[stacks 009U]
noncomputable def restrictModuleSheaf {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) :
    SheafOfModules.{max u w} 𝒪 ⥤ ModuleSheafOnBasis hB 𝒪 :=
  SheafOfModules.pushforward (F := basisInclusion B)
    (S := restrictRingSheafToBasis hB 𝒪)
    (R := 𝒪)
    (𝟙 _)

/-- The members of a basis are a dense subsite of the open subsets. -/
instance basisInclusion_isDenseSubsite {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    Functor.IsDenseSubsite (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)
      (basisInclusion B) where
  isCoverDense' := basisInclusion_isCoverDense hB
  isLocallyFull' := Functor.IsLocallyFull.of_full _
  isLocallyFaithful' := Functor.IsLocallyFaithful.of_faithful _
  functorPushforward_mem_iff := by
    have := basisInclusion_isCoverDense hB
    intro Y S
    exact (Functor.mem_inducedTopology_iff_of_isCoverDense (basisInclusion B)
      (Opens.grothendieckTopology X) S).symm

/-- For a basis `B`, the inclusion of its members in the open subsets is cocontinuous. -/
instance basisInclusion_isCocontinuous {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsCocontinuous
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X) := by
  have := basisInclusion_isDenseSubsite hB
  infer_instance

/-- The restriction of abelian sheaves to a basis is an equivalence. -/
noncomputable instance basisSheafPushforwardContinuous_isEquivalence
    {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    ((basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).IsEquivalence :=
  inferInstance

/-- A morphism of the abelian sheaves of two sheaves of modules is linear if it is linear on the
members of a basis. -/
lemma map_smul_of_isBasis {B : Set (Opens X)} (hB : Opens.IsBasis B)
    {𝒪 : TopCat.Sheaf RingCat X} {M N : SheafOfModules.{max u w} 𝒪}
    (g : (SheafOfModules.toSheaf 𝒪).obj M ⟶ (SheafOfModules.toSheaf 𝒪).obj N)
    (hg : ∀ V ∈ B, ∀ (s : 𝒪.obj.obj (op V)) (x : M.val.obj (op V)),
      g.hom.app (op V) (s • x) = s • show N.val.obj (op V) from g.hom.app (op V) x)
    (U : (Opens X)ᵒᵖ) (r : 𝒪.obj.obj U) (m : M.val.obj U) :
    g.hom.app U (r • m) = r • show N.val.obj U from g.hom.app U m := by
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf 𝒪).obj N)
    (fun V : {V : Opens X // V ∈ B ∧ V ≤ U.unop} ↦ V.1) U.unop (fun V ↦ homOfLE V.2.2)
    (fun x hx ↦ ?_) _ _ fun ⟨V, hVB, hVU⟩ ↦ ?_
  · obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx U.unop.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨V, hVB, hVU⟩, hxV⟩
  · have hnat := NatTrans.naturality_apply g.hom (homOfLE hVU).op
    refine (hnat (r • m)).symm.trans ((congrArg (g.hom.app (op V))
      (M.val.map_smul (homOfLE hVU).op r m)).trans ((hg V hVB _ _).trans ?_))
    exact (congrArg (fun y : N.val.obj (op V) ↦ 𝒪.obj.map (homOfLE hVU).op r • y) (hnat m)).trans
      (N.val.map_smul (homOfLE hVU).op r _).symm

/-- The morphism `M ⟶ N` whose restriction to the basis is `f`. -/
noncomputable def homOfRestrict {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) (M N : SheafOfModules.{max u w} 𝒪)
    (f : (restrictModuleSheaf hB 𝒪).obj M ⟶ (restrictModuleSheaf hB 𝒪).obj N) :
    M ⟶ N :=
  let G := (basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
    (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)
  let key : G.obj ((SheafOfModules.toSheaf 𝒪).obj M) ⟶ G.obj ((SheafOfModules.toSheaf 𝒪).obj N) :=
    (SheafOfModules.toSheaf _).map f
  ⟨PresheafOfModules.homMk (G.preimage key).hom <| map_smul_of_isBasis hB (G.preimage key)
    fun V hV s x ↦ by
      have hf (y : M.val.obj (op V)) :
          (G.preimage key).hom.app (op V) y = f.val.app (op ⟨V, hV⟩) y :=
        ConcreteCategory.congr_hom (congrArg (fun φ : G.obj ((SheafOfModules.toSheaf 𝒪).obj M) ⟶
          G.obj ((SheafOfModules.toSheaf 𝒪).obj N) ↦ φ.hom.app (op ⟨V, hV⟩)) (G.map_preimage key)) y
      exact (hf _).trans (((f.val.app (op ⟨V, hV⟩)).hom.map_smul s x).trans
        (congrArg (fun y : N.val.obj (op V) ↦ s • y) (hf x).symm))⟩

/-- The restriction of `homOfRestrict` to the basis is the given morphism. -/
lemma restrictModuleSheaf_map_homOfRestrict {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) (M N : SheafOfModules.{max u w} 𝒪)
    (f : (restrictModuleSheaf hB 𝒪).obj M ⟶ (restrictModuleSheaf hB 𝒪).obj N) :
    (restrictModuleSheaf hB 𝒪).map (homOfRestrict hB 𝒪 M N f) = f := by
  apply (SheafOfModules.toSheaf _).map_injective
  change ((SheafOfModules.toSheaf 𝒪 ⋙ (basisInclusion B).sheafPushforwardContinuous AddCommGrpCat
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).map
    (homOfRestrict hB 𝒪 M N f)) = (SheafOfModules.toSheaf _).map f
  simp only [Functor.comp_map]
  exact Functor.map_preimage
    ((basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X))
    (show ((basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).obj
      ((SheafOfModules.toSheaf 𝒪).obj M) ⟶
      ((basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).obj
      ((SheafOfModules.toSheaf 𝒪).obj N) from (SheafOfModules.toSheaf _).map f)

end DCAG.BasisRestriction
