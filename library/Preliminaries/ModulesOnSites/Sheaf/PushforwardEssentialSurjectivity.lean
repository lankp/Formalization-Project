/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardEssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.Tags.StacksAttribute

/-!
# The essential image of the direct image of modules along a closed immersion of ringed topoi

Let `i : (Sh(C), O) → (Sh(D), O')` be a morphism of ringed topoi which is a closed immersion of
topoi and whose structure map `i^# : O' ⟶ i_*O` is surjective, and let `I ⊆ O'` be the sectionwise
kernel of `i^#`. [Stacks, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
asserts, among other things, that the essential image of `i_* : Mod(O) ⥤ Mod(O')` consists exactly
of the `O'`-modules `G` annihilated by `I`. This file proves that biconditional.

The direct image factors as
`DCAG.Sheaves.ToposPushforward.pushforwardModuleFunctor i O` followed by restriction of scalars
along `i^#`. Two of the three ingredients are already on this branch:

* restriction of scalars along a locally surjective `i^#` has the `I`-annihilated modules as its
  essential image
  (`DCAG.SheafOfModules.ChangeOfRings.essImage_restrictScalars_iff`, Stacks' inlined step
  "`i_*O = O'/I`");
* those two halves combine into the whole of 08M3's essential-image statement conditionally on the
  essential surjectivity of `pushforwardModuleFunctor i O`
  (`DCAG.Sheaves.PushforwardEssentialImage.essImage_pushforwardModules_iff_of_essSurj`).

What is proved here is that remaining hypothesis, `essSurj_pushforwardModuleFunctor`: for a closed
immersion `i` of topoi, every sheaf of `i_*O`-modules *is* a direct image. The argument is the
cheap one, which never mentions internal module objects. Since `i_*` is fully faithful the counit
`i^{-1}i_*O ⟶ O` is an isomorphism, and it is one of sheaves of *rings* (`ringCounit`,
`isIso_ringCounit_of_isEmbedding`). So for a sheaf `M` of `i_*O`-modules the inverse image
`i^{-1}M` is a sheaf of modules over `i^{-1}i_*O`, hence — by restriction of scalars along the
*inverse* of that ring isomorphism — a sheaf `F` of `O`-modules; and the unit `M ⟶ i_*i^{-1}M` is
an isomorphism because
`DCAG.Sheaves.PushforwardEssentialImage.moduleSheaf_mem_essImage_pushforward` puts the
underlying sheaf of **sets** of `M` in the essential image of `i_*`, where the unit of a fully
faithful right adjoint is invertible. Identifying `i_*i^{-1}M` with `i_*F` is the one place the
counit and the unit have to be compared, and that comparison is exactly the triangle identity of
`i^{-1} ⊣ i_*` (`ringSheafMap_ringUnit_eq`).

## Main definitions

* `DCAG.Sheaves.PushforwardEssentialImage.ringCounit`: the counit `f^{-1}f_*O ⟶ O` of a morphism
  of topoi, as a morphism of sheaves of rings between the transported ring structures.

## Implementation notes

The closed-immersion hypothesis is spent in exactly two places, and nowhere else: through
`MorphismOfTopoi.IsEmbedding` (i.e. full faithfulness of `f_*`) it makes the counit invertible,
and through `IsClosedSubtopos` it puts the underlying sheaf of sets of a module over `f_*O` in the
essential image of `f_*`. Surjectivity of `i^#` is not used here at all; it enters 08M3 only
through the restriction-of-scalars half, which is where
`essImage_pushforwardModules_iff_of_essSurj` consumes it.

Three spelling points cost more than the mathematics:

* `Sheaf.ringSheaf (pushforwardRingSheaf f O)` and `f.pushforward.obj (Sheaf.ringSheaf O)` are
  definitionally but not syntactically equal, so a `rw` in a goal mixing them fails with "motive is
  not type correct". `ringSheafCounit` is therefore a `def` whose **ascribed result type** uses the
  `inverseImageRingSheaf` spelling; a type ascription on the term would not do, since the
  elaborator's `inferType` ignores it. Likewise `pushforwardRingCounitInvApp`, whose ascribed type
  is the one in which the scalar multiplication of a direct-image module is found by instance
  search.
* the two scalar multiplications compared in `directImageModulesObjIso` sit on definitionally equal
  types carrying two `Module` instances, so they are compared through
  `DCAG.Sheaves.RingedToposModules.moduleSMulObj_restrictScalars` rather than by rewriting.
* `asIso` and `inv` are applied with their `IsIso` instance supplied positionally (`@asIso`,
  `@inv`), because instance search does not find an `IsIso` hypothesis that was obtained from a
  `MorphismOfTopoi.IsEmbedding` by projection.

`isIso_of_isIso_moduleSheafFunctor_map` is proved by hand rather than by a reflection instance:
Mathlib gives `SheafOfModules.toSheaf` only `Faithful`, and
`CategoryTheory.Sheaf.moduleSheafFunctor` is not known to reflect isomorphisms. The inverse is
built with `DCAG.Sheaves.RingedToposModules.ofSheafHom`, its additivity and semilinearity being
transported across the bijection on sections.

All five universes are free and independent: `u`, `v` for the source site, `u'`, `v'` for the
target site, and `w` for the sections of the structure sheaves and of the modules. The single
section universe `w` for both topoi is forced by `MorphismOfTopoi (Sheaf J (Type w))
(Sheaf K (Type w))`, which is what the Stacks 03D1 direct image of modules is stated for. The
rings are `RingCat`-valued rather than `CommRingCat`-valued, which is a generalization:
commutativity is used nowhere. The hypothesis `K.HasSheafCompose (forget RingCat.{w})` on the
*target* site is needed here although the conditional statement it discharges does not carry it,
because the inverse-image ring sheaf `f^{-1}f_*O` is formed from the underlying sheaf of sets of
`f_*O`; it is one of the standing instances of a morphism of ringed topoi.

## References

* [Stacks Project, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe w v u v' u'

namespace DCAG.Sheaves.PushforwardEssentialImage

/-! ## Isomorphisms of sheaves of modules detected on the underlying sheaf of sets -/

section ReflectIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] {R : Sheaf J RingCat.{w}}
  {M N : SheafOfModules.{w} R}

/-- A morphism of sheaves of modules whose underlying morphism of sheaves of sets is an
isomorphism is itself an isomorphism: the inverse map on sections is additive and semilinear
because it is the two-sided inverse of a map which is.

Mathlib gives `SheafOfModules.toSheaf` only `CategoryTheory.Functor.Faithful`, so this is proved
directly from `DCAG.Sheaves.RingedToposModules.ofSheafHom` rather than by exhibiting
`Sheaf.moduleSheafFunctor` as a functor reflecting isomorphisms. -/
lemma isIso_of_isIso_moduleSheafFunctor_map (φ : M ⟶ N)
    (h : IsIso ((Sheaf.moduleSheafFunctor R).map φ)) : IsIso φ := by
  let _ := h
  have hsi : ∀ (X : Cᵒᵖ) (x : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R M)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ))
        ((Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map φ) x) = x := by
    intro X x
    rw [← (Sheaf.sectionsFunctor J X).map_comp_apply, IsIso.hom_inv_id,
      (Sheaf.sectionsFunctor J X).map_id_apply]
  have his : ∀ (X : Cᵒᵖ) (y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map φ)
        ((Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y) = y := by
    intro X y
    rw [← (Sheaf.sectionsFunctor J X).map_comp_apply, IsIso.inv_hom_id,
      (Sheaf.sectionsFunctor J X).map_id_apply]
  have hadd : ∀ (X : Cᵒᵖ) (x y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) (x + y) =
        (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) x +
          (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y := by
    intro X x y
    refine (Function.LeftInverse.injective (hsi X)) ?_
    rw [Sheaf.sectionsFunctor_map_moduleSheafFunctor_map_add, his, his, his]
  have hsmul : ∀ (X : Cᵒᵖ) (r : (Sheaf.sectionsFunctor J X).obj (Sheaf.ringSheaf R))
      (y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) (r • y) =
        r • (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y := by
    intro X r y
    refine (Function.LeftInverse.injective (hsi X)) ?_
    rw [Sheaf.sectionsFunctor_map_moduleSheafFunctor_map_smul, his, his]
  refine ⟨ofSheafHom (inv ((Sheaf.moduleSheafFunctor R).map φ)) hadd hsmul,
    hom_ext_moduleSheafFunctor ?_, hom_ext_moduleSheafFunctor ?_⟩ <;>
  rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ofSheafHom,
    CategoryTheory.Functor.map_id] <;> simp

end ReflectIso

end DCAG.Sheaves.PushforwardEssentialImage

end
