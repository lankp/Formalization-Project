/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BilinearNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.ModulesOnSites.Sheaf.InverseImageTensor
public import Preliminaries.Tags.StacksAttribute

/-! # Naturality in the target of the bilinear-pairing bijections

The three bijections that make up the chain of Stacks 03EL —
`DCAG.SheafOfModules.bilinearEquivTensorHom` (the universal property of the tensor product
sheaf, used twice) and `DCAG.SheafOfModules.inverseImageBilinearEquiv` (the inverse image of a
bilinear pairing) — are stated at a fixed sheaf of modules `N` of values. The Yoneda step which
turns the composite chain into an isomorphism of sheaves of modules needs them to be natural in
`N`, and that is what this file supplies.

In each case naturality is with respect to post-composition with a morphism `k : N ⟶ N'` of
sheaves of modules, read on the underlying sheaves of sets as
`(Sheaf.moduleSheafFunctor R).map k`; on the inverse-image side the matching operation
downstairs is the direct image `(directImageModules f O).map k` of `k`.

## Main results

* `DCAG.SheafOfModules.IsBilinearPairing.comp`: a bilinear pairing composed with a morphism
  of sheaves of modules is bilinear. This is what makes post-composition an operation on
  `Bilin_O(A × B, -)` at all.
* `DCAG.SheafOfModules.tensorHomEquivPresheafTensorHom_naturality` and its `symm` form:
  naturality of the sheafification bijection, which is the right-hand naturality of the
  sheafification adjunction.
* `DCAG.SheafOfModules.inverseImagePairingEquiv_naturality` and
  `DCAG.SheafOfModules.inverseImageBilinearEquiv_naturality`: the bijection between pairings
  of the inverse images and pairings into the direct image is natural in the sheaf of values.
  This is step 3 of the chain of Tag 03EL.

## Implementation notes

Every one of these is ultimately `Adjunction.homEquiv_naturality_right`, for the sheafification
adjunction in the tensor-product case and for `f⁻¹ ⊣ f_*` in the inverse-image case; the only
genuine work is `IsBilinearPairing.comp`, which is four applications of the fact that a morphism
of sheaves of modules is additive and linear on sections
(`DCAG.Sheaves.ToposPullback.sectionsFunctor_map_moduleSheafFunctor_map_add` and `_smul`).

Two of the proofs are written in term mode rather than with `rw`, deliberately. The sheaf of
rings of the tensor-product bijections is spelled `DCAG.SheafOfModules.Tensor.ringSheaf O` for a
sheaf of commutative rings `O` in `DCAG.SheafOfModules.bilinearEquivTensorHom`, and
`DCAG.Sheaves.RingedToposModules.commRingSheaf J O.obj _` in the presheaf-level
`DCAG.SheafOfModules.tensorHomOfPairing` which it is built from; likewise the source of
`DCAG.SheafOfModules.inverseImagePairingEquiv` is spelled `f.inverseImage.obj (moduleSheaf O F)`
while its `@[simp]` characterisation is spelled
`moduleSheaf _ ((inverseImageModules f O).obj F)`. The two spellings in each pair are
definitionally equal but not at the `reducible` transparency at which `rw` and `simp` unify, so
`rw` reports "did not find an occurrence" on a pattern that is visibly present. Term mode type-
checks at default transparency and therefore needs no transparency option: `congrArg` and
`Eq.trans` replace the rewrites, and the declared statement absorbs the change of spelling.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w v u

namespace DCAG.SheafOfModules

/-! ## Post-composition of a pairing with a morphism of sheaves of modules -/

section Comp

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {R : Sheaf J RingCat.{w}} {A B N N' : SheafOfModules.{w} R}

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The value on a pair of local sections of a pairing composed with a morphism of sheaves of
modules: apply the morphism to the value of the original pairing. -/
lemma pairingApp_comp (q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N) (k : N ⟶ N')
    (U : Cᵒᵖ) (a : (sectionsFunctor J U).obj (moduleSheaf R A))
    (b : (sectionsFunctor J U).obj (moduleSheaf R B)) :
    pairingApp R (q ≫ (moduleSheafFunctor R).map k) U a b =
      (sectionsFunctor J U).map ((moduleSheafFunctor R).map k) (pairingApp R q U a b) :=
  (sectionsFunctor J U).map_comp_apply q ((moduleSheafFunctor R).map k) _

/-- A bilinear pairing composed with a morphism of sheaves of modules is bilinear, because a
morphism of sheaves of modules is additive and linear on sections. This is the action of
`Bilin_O(A × B, -)` on morphisms. -/
lemma IsBilinearPairing.comp {q : moduleSheaf R A ⨯ moduleSheaf R B ⟶ moduleSheaf R N}
    (hq : IsBilinearPairing R q) (k : N ⟶ N') :
    IsBilinearPairing R (q ≫ (moduleSheafFunctor R).map k) where
  add_left U a a' b := by
    simp only [pairingApp_comp, hq.add_left, sectionsFunctor_map_moduleSheafFunctor_map_add]
  add_right U a b b' := by
    simp only [pairingApp_comp, hq.add_right, sectionsFunctor_map_moduleSheafFunctor_map_add]
  smul_left U r a b := by
    simp only [pairingApp_comp, hq.smul_left, sectionsFunctor_map_moduleSheafFunctor_map_smul]
  smul_right U r a b := by
    simp only [pairingApp_comp, hq.smul_right, sectionsFunctor_map_moduleSheafFunctor_map_smul]

end Comp

/-! ## Naturality of the presheaf-level universal property -/

section PresheafTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J
    (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O)}
  {A B N N' : SheafOfModules.{w} (commRingSheaf J O hO)}

/-- The morphism out of the objectwise tensor product determined by a bilinear pairing is
natural in the sheaf of values. -/
lemma tensorHomOfPairing_comp
    {q : moduleSheaf (commRingSheaf J O hO) A ⨯ moduleSheaf (commRingSheaf J O hO) B ⟶
      moduleSheaf (commRingSheaf J O hO) N}
    (hq : IsBilinearPairing (commRingSheaf J O hO) q) (k : N ⟶ N') :
    tensorHomOfPairing (hq.comp k) = tensorHomOfPairing hq ≫ k.val := by
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  exact pairingApp_comp q k U a b

end PresheafTensor

/-! ## Naturality of the inverse-image bijection -/

section InverseImage

universe w' v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'}) (F G : SheafOfModules.{w'} O)
  {N N' : SheafOfModules.{w} (inverseImageRingSheaf f O)}

/-- The bijection between pairings of the inverse images of two sheaves of modules and pairings
into the direct image is natural in the sheaf of values, the morphism downstairs being the
direct image of the morphism upstairs. -/
lemma inverseImagePairingEquiv_naturality
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) (k : N ⟶ N') :
    inverseImagePairingEquiv f O F G N'
        (q ≫ (moduleSheafFunctor (inverseImageRingSheaf f O)).map k) =
      inverseImagePairingEquiv f O F G N q ≫
        (moduleSheafFunctor O).map ((directImageModules f O).map k) :=
  (congrArg (fun t ↦ f.adj.homEquiv (moduleSheaf O F ⨯ moduleSheaf O G)
        (moduleSheaf (inverseImageRingSheaf f O) N') t)
      (Category.assoc (prodComparison f.inverseImage (moduleSheaf O F) (moduleSheaf O G)) q
        ((moduleSheafFunctor (inverseImageRingSheaf f O)).map k)).symm).trans
    (f.adj.homEquiv_naturality_right
      (prodComparison f.inverseImage (moduleSheaf O F) (moduleSheaf O G) ≫ q)
      ((moduleSheafFunctor (inverseImageRingSheaf f O)).map k))

/-- **The bilinear pairings of the inverse images are the bilinear pairings into the direct
image, naturally in the sheaf of values.** This is the naturality in `N` of step 3 of the chain
of bijections of Tag 03EL. -/
lemma inverseImageBilinearEquiv_naturality
    (q : { q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
          moduleSheaf (inverseImageRingSheaf f O) N //
      IsBilinearPairing (inverseImageRingSheaf f O) q }) (k : N ⟶ N') :
    (inverseImageBilinearEquiv f O F G N'
          ⟨q.1 ≫ (moduleSheafFunctor (inverseImageRingSheaf f O)).map k, q.2.comp k⟩).1 =
      (inverseImageBilinearEquiv f O F G N q).1 ≫
        (moduleSheafFunctor O).map ((directImageModules f O).map k) :=
  inverseImagePairingEquiv_naturality f O F G q.1 k

end InverseImage

end DCAG.SheafOfModules

end
