/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BilinearNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InverseImageTensor

/-!
# Naturality of bilinear pairings in the target

## Main results

* `DCAG.SheafOfModules.tensorHomOfPairing_comp`: the morphism out of the tensor product of a
  bilinear pairing is natural in the target.
* `DCAG.SheafOfModules.inverseImageBilinearEquiv_naturality`: the bijection between bilinear
  pairings of inverse images and bilinear pairings into the direct image is natural in the target.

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
morphism of sheaves of modules is additive and linear on sections. -/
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

/-- The bijection between pairings of inverse images and pairings into the direct image is natural
in the target. -/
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

/-- The bilinear pairings of the inverse images are the bilinear pairings into the direct image,
naturally in the sheaf of values. -/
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
