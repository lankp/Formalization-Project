/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/HigherRankIrreducibleCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on supports, with those
of StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean.
-/
module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian

/-!
# Supports and morphisms of modules on a scheme

The support of a module on a scheme under monomorphisms, epimorphisms, cokernels and direct images
along closed immersions, read off from the stalks.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.supp_subset_of_mono` and
  `DCAG.AlgebraicGeometry.CoherentDevissage.supp_subset_of_epi`: supports of submodules and
  quotients.
* `DCAG.AlgebraicGeometry.CoherentDevissage.notMem_supp_cokernel_of_isIso_restrict`: the cokernel of
  a morphism which is an isomorphism over an open set is supported outside of it.
* `AlgebraicGeometry.supp_pushforward_of_isClosedImmersion`: the support of the direct image of a
  module along a closed immersion is the image of its support.

## References

* [Stacks Project, Tag 01AS](https://stacks.math.columbia.edu/tag/01AS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F G H : X.Modules}

/-! ### Maps on stalks -/

/-- An epimorphism of modules on a scheme is surjective on the stalk at every point. -/
theorem stalk_surjective_of_epi (f : F ⟶ G) [Epi f] (x : X) :
    Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom) :=
  have : Epi (C := _root_.SheafOfModules.{u} X.ringCatSheaf) f := inferInstanceAs (Epi f)
  (AlgebraicGeometry.epi_iff_stalk_surjective X.ringCatSheaf f).mp this x

/-- A monomorphism of modules on a scheme is injective on the stalk at every point. -/
theorem stalk_injective_of_mono (f : F ⟶ G) [Mono f] (x : X) :
    Function.Injective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom) := by
  have : Mono ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f) := by
    have : (TopCat.Sheaf.forget Ab (TopCat.of X)).ReflectsMonomorphisms :=
      Functor.reflectsMonomorphisms_of_faithful _
    apply (TopCat.Sheaf.forget Ab (TopCat.of X)).mono_of_mono_map
    change Mono ((Scheme.Modules.toPresheaf X).map f)
    infer_instance
  exact (AddCommGrpCat.mono_iff_injective _).mp ((TopCat.Presheaf.mono_iff_stalk_mono
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map f)).mp this x)

/-- If `f ≫ g` is surjective on the stalk at `x` and `g` is a monomorphism, then `f` is surjective
on the stalk at `x`. -/
theorem stalk_surjective_of_comp (f : F ⟶ G) (g : G ⟶ H) [Mono g] (x : X)
    (h : Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf (f ≫ g))).hom)) :
    Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom) := by
  let T := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  intro b
  obtain ⟨a, ha⟩ := h ((T.map g).hom b)
  refine ⟨a, stalk_injective_of_mono g x (Eq.trans ?_ ha)⟩
  exact (ConcreteCategory.congr_hom (T.map_comp f g) a).symm

/-- A morphism of modules which restricts to an isomorphism over an open `U` is an isomorphism on
the stalk at every point of `U`. -/
theorem isIso_stalk_of_isIso_restrict (f : F ⟶ G) (U : X.Opens) (x : X) (hx : x ∈ U)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)] :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map (Scheme.Modules.Hom.mapPresheaf f)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso U.ι (⟨x, hx⟩ : U)) f).mp
    (by dsimp only [Functor.comp_map]; infer_instance)

/-! ### Supports -/

/-- If a morphism is surjective on the stalk at `x` and the target is supported at `x`, then so is
the source. -/
theorem mem_supp_of_stalk_surjective (f : F ⟶ G) (x : X)
    (hf : Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom))
    (hx : x ∈ SheafOfModules.supp G) : x ∈ SheafOfModules.supp F := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, rfl⟩ := hf s
  exact ⟨t, fun h => hs (h ▸ map_zero _)⟩

/-- The support of a quotient of a module is contained in the support of the module. -/
theorem supp_subset_of_epi (f : F ⟶ G) [Epi f] :
    SheafOfModules.supp G ⊆ SheafOfModules.supp F :=
  fun x => mem_supp_of_stalk_surjective f x (stalk_surjective_of_epi f x)

/-- The support of a submodule is contained in the support of the module. -/
theorem supp_subset_of_mono (f : F ⟶ G) [Mono f] :
    SheafOfModules.supp F ⊆ SheafOfModules.supp G := fun x ⟨_, ha⟩ =>
  ⟨_, fun h => ha (stalk_injective_of_mono f x (h.trans (map_zero _).symm))⟩

/-- A point at which a morphism is surjective on stalks is not in the support of its cokernel. -/
theorem notMem_supp_cokernel_of_stalk_surjective (f : F ⟶ G) (x : X)
    (hf : Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom)) :
    x ∉ SheafOfModules.supp (cokernel f) := by
  rintro ⟨b, hb⟩
  let T := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  have hz : T.map f ≫ T.map (cokernel.π f) = 0 := by
    rw [← T.map_comp, cokernel.condition, T.map_zero]
  obtain ⟨a, rfl⟩ := stalk_surjective_of_epi (cokernel.π f) x b
  obtain ⟨c, rfl⟩ := hf a
  exact hb (ConcreteCategory.congr_hom hz c)

/-- The cokernel of a morphism which restricts to an isomorphism over an open set is supported
outside of that open set. -/
theorem notMem_supp_cokernel_of_isIso_restrict (f : F ⟶ G) (U : X.Opens) (x : X) (hx : x ∈ U)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)] :
    x ∉ SheafOfModules.supp (cokernel f) :=
  have := isIso_stalk_of_isIso_restrict f U x hx
  notMem_supp_cokernel_of_stalk_surjective f x (ConcreteCategory.bijective_of_isIso _).2

end DCAG.AlgebraicGeometry.CoherentDevissage

/-! ### Direct images along closed immersions -/

namespace AlgebraicGeometry

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules)

/-- The stalk of the direct image `i_* G` along a closed immersion at `i z` is nonzero if and only
if the stalk of `G` at `z` is. -/
theorem nontrivial_stalk_pushforward_iff (z : Z) :
    Nontrivial ((show TopCat.Presheaf Ab.{u} (TopCat.of X) from
        ((Scheme.Modules.pushforward i).obj G).val.presheaf).stalk (i.base z)) ↔
      Nontrivial ((show TopCat.Presheaf Ab.{u} (TopCat.of Z) from
        G.val.presheaf).stalk z) :=
  have _ : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.base
      (show TopCat.Presheaf Ab.{u} (TopCat.of Z) from G.val.presheaf) z) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u}
      i.isClosedEmbedding.isInducing _ z
  Equiv.nontrivial_congr
    (asIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.base
      (show TopCat.Presheaf Ab.{u} (TopCat.of Z) from
        G.val.presheaf) z)).addCommGroupIsoToAddEquiv.toEquiv

/-- The point `i z` is in the support of the direct image `i_* G` along a closed immersion if and
only if `z` is in the support of `G`. -/
theorem mem_supp_pushforward_iff (z : Z) :
    i.base z ∈ SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) ↔
      z ∈ SheafOfModules.supp G :=
  (SheafOfModules.mem_supp_iff_nontrivial_stalk
      ((Scheme.Modules.pushforward i).obj G) (i.base z)).trans
    ((nontrivial_stalk_pushforward_iff i G z).trans
      (SheafOfModules.mem_supp_iff_nontrivial_stalk G z).symm)

/-- A point outside the image of a closed immersion is not in the support of a direct image along
it. -/
theorem notMem_supp_pushforward_of_notMemRange (x : X) (hx : x ∉ Set.range i.base) :
    x ∉ SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) :=
  have hzero : IsZero ((show TopCat.Presheaf Ab.{u} (TopCat.of X) from
        ((Scheme.Modules.pushforward i).obj G).val.presheaf).stalk x) :=
    closedInclusion_pushforward_stalk_isZero_of_not_mem_range
      (TopCat.of Z) (TopCat.of X) i.base i.isClosedEmbedding
      ⟨(Scheme.Modules.toPresheaf Z).obj G, Scheme.Modules.isSheaf G⟩ x hx
  fun hmem => (not_nontrivial_iff_subsingleton.mpr
      (AddCommGrpCat.subsingleton_of_isZero hzero))
    ((SheafOfModules.mem_supp_iff_nontrivial_stalk
      ((Scheme.Modules.pushforward i).obj G) x).mp hmem)

/-- The support of the direct image of a module along a closed immersion is the image of its
support. -/
theorem supp_pushforward_of_isClosedImmersion :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G) =
      i.base '' SheafOfModules.supp G := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · by_cases hr : x ∈ Set.range i.base
    · obtain ⟨z, rfl⟩ := hr
      exact ⟨z, (mem_supp_pushforward_iff i G z).mp hx, rfl⟩
    · exact absurd hx (notMem_supp_pushforward_of_notMemRange i G x hr)
  · rintro ⟨z, hz, rfl⟩
    exact (mem_supp_pushforward_iff i G z).mpr hz

end AlgebraicGeometry

end
