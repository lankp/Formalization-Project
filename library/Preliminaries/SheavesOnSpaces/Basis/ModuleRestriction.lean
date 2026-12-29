/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Basis/ModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Restricting sheaves of modules to a basis (Stacks 009U)

Let `X` be a topological space, `B` a basis for its topology, and `𝒪` a sheaf of
rings on `X`. Viewing `B` as the full subcategory `BasisCat B` of `Opens X`, the
inclusion `basisInclusion B : BasisCat B ⥤ Opens X` is cover dense, locally full
and locally faithful for the standard topology on `Opens X`, hence a dense
subsite; `basisGrothendieckTopology` is the topology it induces on `BasisCat B`.
Pushing `𝒪` forward along the inclusion gives the restricted ring sheaf `𝒪|_B`,
and `restrictModuleSheaf` is the induced functor
`SheafOfModules 𝒪 ⥤ SheafOfModules (𝒪|_B)`.

The main result is that this restriction functor is an equivalence. The
formalization factors it through the Comparison Lemma for the underlying sheaves
of abelian groups: `sheafPushforwardContinuous` for `AddCommGrpCat` is an
equivalence because the inclusion is a dense subsite, and `SheafOfModules.toSheaf`
is faithful and reflects isomorphisms, so restriction of module sheaves is
faithful for free. Fullness is obtained by lifting a morphism of restricted module
sheaves to the group-sheaf level, where the lift is automatically `𝒪`-linear
because linearity is a local condition checked on basis opens. Essential
surjectivity transports the module structure of a sheaf on `B` back along the
counit of the group-sheaf equivalence: the scalar action on an open `U` is defined
by gluing the actions prescribed on the basis opens contained in `U`, which is
legitimate exactly because those opens cover `U`.

This is the module analogue of Stacks 009H for sheaves of sets.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace DCAG.BasisRestriction

universe u w

-- `TopCat.Sheaf` is a plain `def` for `CategoryTheory.Sheaf (Opens.grothendieckTopology X) C`.
-- Since Lean 4.34 instance synthesis will not unfold a semireducible definition, so without
-- this the `Category (SheafOfModules 𝒪)` instance cannot be matched against a sheaf of rings
-- presented as `𝒪 : TopCat.Sheaf RingCat X`.
attribute [local instance_reducible] TopCat.Sheaf

-- Likewise `PresheafOfModules.presheaf` is a plain `def`, so the module-sections spelling
-- `M.val.obj (op V)` and the underlying-abelian-group spelling `M.toSheaf.obj.obj (op V)` are
-- identified only by unfolding it; without this `rw`/`simp` cannot build a motive across the two.
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf

variable {X : TopCat.{u}}

/-- The full subcategory of `Opens X` consisting of basis elements. -/
abbrev BasisCat (B : Set (Opens X)) : Type _ :=
  ObjectProperty.FullSubcategory ((· ∈ B) : Opens X → Prop)

/-- The inclusion functor from the basis category to `Opens X`. -/
abbrev basisInclusion (B : Set (Opens X)) : BasisCat B ⥤ Opens X :=
  ObjectProperty.ι _

/-- When `B` is a basis, the inclusion `BasisCat B ⥤ Opens X` is locally cover dense
with respect to the standard Grothendieck topology on `Opens X`. -/
lemma locallyCoverDense_of_isBasis {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).LocallyCoverDense (Opens.grothendieckTopology X) := by
  refine ⟨fun V T x hx => ?_⟩
  obtain ⟨W, f, hf, hxW⟩ := T.property x hx
  obtain ⟨_, ⟨U', hU'B, rfl⟩, hxU', hU'W⟩ := hB.exists_subset_of_mem_open hxW W.2
  have hU'V : (U' : Opens X) ≤ (basisInclusion B).obj V := le_trans hU'W (leOfHom f)
  let g : (⟨U', hU'B⟩ : BasisCat B) ⟶ V := ObjectProperty.homMk (homOfLE hU'V)
  have hg_in_pullback : (Sieve.functorPullback (basisInclusion B) T.val).arrows g := by
    rw [Sieve.functorPullback_apply, Presieve.functorPullback_mem,
      show (basisInclusion B).map g = homOfLE hU'W ≫ f from Subsingleton.elim _ _]
    exact T.val.downward_closed hf (homOfLE hU'W)
  exact ⟨_, (basisInclusion B).map g, Sieve.image_mem_functorPushforward _ _ hg_in_pullback, hxU'⟩

/-- The Grothendieck topology on the basis category induced from the standard
Grothendieck topology on `Opens X`. -/
noncomputable def basisGrothendieckTopology {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    GrothendieckTopology (BasisCat B) :=
  letI : (basisInclusion B).LocallyCoverDense (Opens.grothendieckTopology X) :=
    locallyCoverDense_of_isBasis hB
  (basisInclusion B).inducedTopology (Opens.grothendieckTopology X)

/-- The basis inclusion is cover dense with respect to the standard Grothendieck topology. -/
lemma basisInclusion_isCoverDense {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsCoverDense (Opens.grothendieckTopology X) := by
  refine ⟨fun U x hx => ?_⟩
  obtain ⟨_, ⟨W, hWB, rfl⟩, hxW, hWU⟩ := hB.exists_subset_of_mem_open hx U.2
  exact ⟨W, homOfLE hWU, ⟨⟨⟨W, hWB⟩, 𝟙 _, homOfLE hWU, by simp⟩⟩, hxW⟩

/-- The inclusion functor is continuous between the induced topology and the
standard topology on `Opens X`. -/
instance basisInclusion_isContinuous {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsContinuous
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X) := by
  unfold basisGrothendieckTopology
  infer_instance

/-- The restriction of a sheaf of rings on `X` to the basis category `B`. -/
noncomputable def restrictRingSheafToBasis {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) : Sheaf (basisGrothendieckTopology hB) RingCat :=
  ((basisInclusion B).sheafPushforwardContinuous RingCat
    (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).obj 𝒪

/-- The category of sheaves of `𝒪|_B`-modules on the basis `B`. -/
abbrev ModuleSheafOnBasis {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) : Type _ :=
  SheafOfModules.{max u w} (restrictRingSheafToBasis hB 𝒪)

/-- The restriction-to-`B` functor on sheaves of `𝒪`-modules.

This is defined as the pushforward along the inclusion `B ↪ Opens X`, applied to
sheaves of modules. The ring-level pushforward sends `𝒪` to its restriction
`𝒪|_B`, so the module-level pushforward goes from `SheafOfModules 𝒪` to
`SheafOfModules (𝒪|_B)`. -/
@[stacks 009U]
noncomputable def restrictModuleSheaf {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) :
    SheafOfModules.{max u w} 𝒪 ⥤ ModuleSheafOnBasis hB 𝒪 :=
  SheafOfModules.pushforward (F := basisInclusion B)
    (S := restrictRingSheafToBasis hB 𝒪)
    (R := 𝒪)
    (𝟙 _)

/-- The basis inclusion is a dense subsite: the induced topology is characterized by
    functorPushforward membership. -/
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

/-- The basis inclusion is cocontinuous (from the induced topology to the standard one). -/
instance basisInclusion_isCocontinuous {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    (basisInclusion B).IsCocontinuous
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X) := by
  have := basisInclusion_isDenseSubsite hB
  infer_instance

/-- The sheaf pushforward along the basis inclusion is an equivalence for AddCommGrpCat.
    This is the Comparison Lemma for Grothendieck topologies (Stacks 00XZ). -/
noncomputable instance basisSheafPushforwardContinuous_isEquivalence
    {B : Set (Opens X)} (hB : Opens.IsBasis B) :
    ((basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).IsEquivalence :=
  inferInstance

/-- Given a morphism f between restricted module sheaves, construct a preimage
    by lifting through the sheaf-level equivalence. The lifted group-sheaf morphism
    is automatically linear (by separation). -/
noncomputable def restrictModuleSheaf_preimage {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) (M N : SheafOfModules.{max u w} 𝒪)
    (f : (restrictModuleSheaf hB 𝒪).obj M ⟶ (restrictModuleSheaf hB 𝒪).obj N) :
    M ⟶ N := by
  let G := (basisInclusion B).sheafPushforwardContinuous AddCommGrpCat.{max u w}
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)
  let key : G.obj ((SheafOfModules.toSheaf 𝒪).obj M) ⟶
             G.obj ((SheafOfModules.toSheaf 𝒪).obj N) :=
    (SheafOfModules.toSheaf _).map f
  let g' := G.preimage key
  have hlin : ∀ (V : Opens X), V ∈ B → ∀ (s : 𝒪.obj.obj (op V))
      (x : ((SheafOfModules.toSheaf 𝒪).obj M).obj.obj (op V)),
      ConcreteCategory.hom (g'.hom.app (op V))
          (ConcreteCategory.hom ((M.val.obj (op V)).smul s).asHom x) =
        ConcreteCategory.hom ((N.val.obj (op V)).smul s).asHom
          (ConcreteCategory.hom (g'.hom.app (op V)) x) := by
    intro V hVB s x
    have hf : ∀ y : ((SheafOfModules.toSheaf 𝒪).obj M).obj.obj (op V),
        ConcreteCategory.hom (g'.hom.app (op V)) y =
          ConcreteCategory.hom (f.val.app (op ⟨V, hVB⟩)) y := by
      intro y
      have h : g'.hom.app (op V) = key.hom.app (op ⟨V, hVB⟩) :=
        congrArg (fun φ => φ.hom.app (op ⟨V, hVB⟩)) (G.map_preimage key)
      simp only [h, key]
      rfl
    rw [hf, hf]
    exact LinearMap.map_smul (ModuleCat.Hom.hom (f.val.app (op ⟨V, hVB⟩))) s x
  exact SheafOfModules.Hom.mk (PresheafOfModules.Hom.mk (fun U =>
    ModuleCat.homMk (g'.hom.app U) (by
      intro r
      apply ConcreteCategory.hom_ext
      intro m
      apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf 𝒪).obj N)
        (fun (V : { V : Opens X // V ∈ B ∧ V ≤ U.unop }) => V.1) U.unop (fun V => homOfLE V.2.2)
        (by
          intro x hx
          rw [Opens.mem_iSup]
          obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx U.unop.isOpen
          exact ⟨⟨V, hVB, hVU⟩, hxV⟩)
      intro ⟨V, hVB, hVU⟩
      simp only [ConcreteCategory.comp_apply]
      let res_r := ConcreteCategory.hom (𝒪.obj.map (homOfLE hVU).op) r
      let res_m := ConcreteCategory.hom
        (((SheafOfModules.toSheaf 𝒪).obj M).obj.map (homOfLE hVU).op) m
      have lhs : ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj N).obj.map (homOfLE hVU).op)
          (ConcreteCategory.hom ((N.val.obj U).smul r).asHom
            (ConcreteCategory.hom (g'.hom.app U) m)) =
          ConcreteCategory.hom ((N.val.obj (op V)).smul res_r).asHom
            (ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj N).obj.map (homOfLE hVU).op)
              (ConcreteCategory.hom (g'.hom.app U) m)) :=
        PresheafOfModules.map_smul N.val (homOfLE hVU).op r
          (ConcreteCategory.hom (g'.hom.app U) m)
      have lhs2 : ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj N).obj.map (homOfLE hVU).op)
          (ConcreteCategory.hom (g'.hom.app U) m) =
          ConcreteCategory.hom (g'.hom.app (op V)) res_m :=
        (NatTrans.naturality_apply g'.hom (homOfLE hVU).op m).symm
      have rhs : ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj N).obj.map (homOfLE hVU).op)
          (ConcreteCategory.hom (g'.hom.app U)
            (ConcreteCategory.hom ((M.val.obj U).smul r).asHom m)) =
          ConcreteCategory.hom (g'.hom.app (op V))
            (ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj M).obj.map (homOfLE hVU).op)
              (ConcreteCategory.hom ((M.val.obj U).smul r).asHom m)) :=
        (NatTrans.naturality_apply g'.hom (homOfLE hVU).op
          (ConcreteCategory.hom ((M.val.obj U).smul r).asHom m)).symm
      have rhs2 : ConcreteCategory.hom (((SheafOfModules.toSheaf 𝒪).obj M).obj.map (homOfLE hVU).op)
          (ConcreteCategory.hom ((M.val.obj U).smul r).asHom m) =
          ConcreteCategory.hom ((M.val.obj (op V)).smul res_r).asHom res_m :=
        PresheafOfModules.map_smul M.val (homOfLE hVU).op r m
      convert lhs.trans ((congrArg _ lhs2).trans
        ((hlin V hVB res_r res_m).symm.trans ((congrArg _ rhs2.symm).trans rhs.symm))) using 1)) (by
      intro _ _ f₁
      ext m
      exact NatTrans.naturality_apply g'.hom f₁ m))

/-- The preimage constructed above maps to the original morphism. -/
lemma restrictModuleSheaf_preimage_spec {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (𝒪 : TopCat.Sheaf RingCat X) (M N : SheafOfModules.{max u w} 𝒪)
    (f : (restrictModuleSheaf hB 𝒪).obj M ⟶ (restrictModuleSheaf hB 𝒪).obj N) :
    (restrictModuleSheaf hB 𝒪).map (restrictModuleSheaf_preimage hB 𝒪 M N f) = f := by
  apply (SheafOfModules.toSheaf _).map_injective
  change ((SheafOfModules.toSheaf 𝒪 ⋙ (basisInclusion B).sheafPushforwardContinuous AddCommGrpCat
      (basisGrothendieckTopology hB) (Opens.grothendieckTopology X)).map
    (restrictModuleSheaf_preimage hB 𝒪 M N f)) = (SheafOfModules.toSheaf _).map f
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
