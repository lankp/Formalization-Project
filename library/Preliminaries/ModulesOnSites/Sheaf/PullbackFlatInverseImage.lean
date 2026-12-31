/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackFlatInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FactorizationSheafSections
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalenceIff
public import Preliminaries.ModulesOnSites.Sheaf.PullbackFlatExtendScalars
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackJointEpi
public import Preliminaries.SitesAndSheaves.Topos.TypeSheafJointEpi

/-!
# The pullback of a flat sheaf of modules is flat

Let `f` be a morphism of ringed topoi and `G` a flat sheaf of modules on its target.

## Main results

* `DCAG.Sheaves.RingedToposModules.isFlat_pullbackModules`: the pullback `f^*G` is flat.
* `DCAG.Sheaves.RingedToposModules.isFlat_inverseImageModules_of_isFlat`: the inverse image `f⁻¹G`
  is flat.

## References

* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 05V4](https://stacks.math.columbia.edu/tag/05V4)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules (IsFlat)
open AlgebraicGeometry

universe v u w v' u' w'

namespace DCAG.Sheaves.RelationSheaf

/-! ## Base change along an epimorphism -/

section Criterion

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (O : Sheaf J CommRingCat.{w})
  (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) (n : ℕ)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- Sheaves have countable coproducts. -/
lemma hasColimitsOfShape_discreteNat [HasSheafify J (Type w)] :
    HasColimitsOfShape (Discrete ℕ) (Sheaf J (Type w)) :=
  ⟨fun G => Limits.HasColimit.mk
    ⟨Sheaf.sheafifyCocone (Limits.colimit.cocone (G ⋙ sheafToPresheaf J (Type w))),
      Sheaf.isColimitSheafifyCocone _ (Limits.colimit.isColimit _)⟩⟩

/-- The identification of the sections of the sheaf of `n`-term relations with the `n`-term
relations is natural in the object. -/
lemma relationSheafSectionsEquiv_naturality {X Y : Cᵒᵖ} (g : X ⟶ Y)
    (y : (relationSheaf (DCAG.commRingSheafToRingSheaf O) F n).obj.obj X) :
    relationSheafSectionsEquiv O F n Y
        ((relationSheaf (DCAG.commRingSheafToRingSheaf O) F n).obj.map g y) =
      DCAG.SheafOfModules.relationRestrict O F g
        (relationSheafSectionsEquiv O F n X y) := by
  have h := ConcreteCategory.congr_hom ((relationSheafIso O F n).hom.naturality g) y
  rw [types_comp_apply, types_comp_apply] at h
  exact h

variable [HasSheafify J (Type w)]
  [HasCoproduct (fun l : ℕ =>
    factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l)]

/-- If every relation between `n` sections of `F` factors locally through a finite free module, then
the morphism from the coproduct of the sheaves of factorizations to the sheaf of relations is an
epimorphism. -/
theorem epi_sigmaDesc_factorizationToRelation_of_isLocallySurjective
    (h : Presheaf.IsLocallySurjective J
      (DCAG.SheafOfModules.relationOfFactorization O F n)) :
    Epi (Limits.Sigma.desc (fun l : ℕ =>
      factorizationToRelation (DCAG.commRingSheafToRingSheaf O) F n l
        (DCAG.Sheaves.ToposPullback.commRingSheaf_mul_comm O))) := by
  refine DCAG.Sheaves.TypeSheaf.epi_sigmaDesc_of_forall_exists_covering _ _ (fun U q => ?_)
  refine ⟨Presheaf.imageSieve (DCAG.SheafOfModules.relationOfFactorization O F n)
    (relationSheafSectionsEquiv O F n (op U) q), h.imageSieve_mem _, ?_⟩
  intro V g hg
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := exists_sections_of_factorizationData O F n x.1 (op V)
    (DCAG.Sheaves.ToposPullback.commRingSheaf_mul_comm O) x.2
  refine ⟨x.1, y, ?_⟩
  refine (relationSheafSectionsEquiv O F n (op V)).injective ?_
  refine hy.trans (Eq.trans ?_ (relationSheafSectionsEquiv_naturality O F n g.op q).symm)
  exact hx

/-- If the morphism from the coproduct of the sheaves of factorizations to the sheaf of relations is
an epimorphism, then every relation factors locally. -/
theorem isLocallySurjective_relationOfFactorization_of_epi
    (h : Epi (Limits.Sigma.desc (fun l : ℕ =>
      factorizationToRelation (DCAG.commRingSheafToRingSheaf O) F n l
        (DCAG.Sheaves.ToposPullback.commRingSheaf_mul_comm O)))) :
    Presheaf.IsLocallySurjective J
      (DCAG.SheafOfModules.relationOfFactorization O F n) := by
  have := h
  refine ⟨fun {U} p => ?_⟩
  obtain ⟨S, hS, hfac⟩ := DCAG.Sheaves.TypeSheaf.exists_covering_of_epi_sigmaDesc
    (fun l : ℕ => factorizationSheaf (DCAG.commRingSheafToRingSheaf O) F n l)
    (fun l : ℕ => factorizationToRelation (DCAG.commRingSheafToRingSheaf O) F n l
      (DCAG.Sheaves.ToposPullback.commRingSheaf_mul_comm O))
    U ((relationSheafSectionsEquiv O F n (op U)).symm p)
  refine J.superset_covering ?_ hS
  intro V g hg
  obtain ⟨l, a, ha⟩ := hfac g hg
  refine ⟨⟨l, factorizationSheafSectionsEquiv O F n l (op V) a⟩, ?_⟩
  refine (relationSheafSectionsEquiv_factorizationToRelation O F n l (op V)
    (DCAG.Sheaves.ToposPullback.commRingSheaf_mul_comm O) a).symm.trans ?_
  refine Eq.trans (congrArg (relationSheafSectionsEquiv O F n (op V)) ha) ?_
  refine (relationSheafSectionsEquiv_naturality O F n g.op
    ((relationSheafSectionsEquiv O F n (op U)).symm p)).trans ?_
  exact congrArg (DCAG.SheafOfModules.relationRestrict O F g.op)
    ((relationSheafSectionsEquiv O F n (op U)).apply_symm_apply p)

end Criterion

end DCAG.Sheaves.RelationSheaf

namespace DCAG.SheafOfModules

/-- A sheaf of modules is flat if and only if the morphisms from factorizations to relations are
locally surjective. -/
theorem isFlat_iff_isLocallySurjective_relationOfFactorization_freeUniverse
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O)) :
    SheafOfModules.IsFlat F ↔
      ∀ n : ℕ, Presheaf.IsLocallySurjective J (relationOfFactorization O F n) :=
  (isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse O F).trans
    (hasLocalSingleRelationFactorizations_iff_isLocallySurjective O F)

end DCAG.SheafOfModules

/-! ## Flatness of the inverse image -/

namespace DCAG.Sheaves.ToposPullback

open DCAG.Sheaves.RelationSheaf
open DCAG.SheafOfModules (isFlat_iff_isLocallySurjective_relationOfFactorization_freeUniverse)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [J.HasSheafCompose (forget RingCat.{w})]
  [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w'}]
  [HasSheafify J (Type w)] [HasSheafify K (Type w')]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w))
  [PreservesFiniteLimits Φ] [Φ.PreservesEpimorphisms]
  (O : Sheaf K CommRingCat.{w'})
  (G : _root_.SheafOfModules.{w'} (DCAG.commRingSheafToRingSheaf O))

/-- Let `Φ` be a left exact functor between categories of sheaves of sets that preserves coproducts
and epimorphisms. The image under `Φ` of a flat sheaf of modules is flat. -/
@[sga "4 V 1.7.1" "A' = u⁻¹A", sga "4 VI 8.6.4" "special case"]
theorem isFlat_pullbackModuleObj_of_isFlat
    [∀ n : ℕ, Limits.PreservesColimit (Discrete.functor (fun l : ℕ =>
      factorizationSheaf (DCAG.commRingSheafToRingSheaf O) G n l)) Φ]
    (hG : SheafOfModules.IsFlat G) :
    SheafOfModules.IsFlat (O := pullbackCommRingSheaf J Φ O)
      (pullbackModuleObj J Φ (DCAG.commRingSheafToRingSheaf O) G) := by
  have := hasColimitsOfShape_discreteNat (J := J)
  have := hasColimitsOfShape_discreteNat (J := K)
  refine (isFlat_iff_isLocallySurjective_relationOfFactorization_freeUniverse
    (pullbackCommRingSheaf J Φ O)
    (pullbackModuleObj J Φ (DCAG.commRingSheafToRingSheaf O) G)).2 (fun n => ?_)
  have hdown : Presheaf.IsLocallySurjective K
      (DCAG.SheafOfModules.relationOfFactorization O G n) :=
    (isFlat_iff_isLocallySurjective_relationOfFactorization_freeUniverse O G).1 hG n
  have hepi := epi_sigmaDesc_factorizationToRelation_of_isLocallySurjective O G n hdown
  refine isLocallySurjective_relationOfFactorization_of_epi
    (pullbackCommRingSheaf J Φ O)
    (pullbackModuleObj J Φ (DCAG.commRingSheafToRingSheaf O) G) n ?_
  exact epi_sigmaDesc_factorizationToRelation_map J Φ (DCAG.commRingSheafToRingSheaf O) G n
    (commRingSheaf_mul_comm O) hepi

end DCAG.Sheaves.ToposPullback

/-! ## Pullback along a morphism of ringed topoi -/

namespace DCAG.Sheaves.RingedToposModules

open DCAG.Sheaves.ToposPullback DCAG.Sheaves.RelationSheaf

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  (f : RingedToposHom X Y)
  (G : _root_.SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))

/-- The inverse image of a flat sheaf of modules along a morphism of ringed topoi is flat over the
inverse image of the structure sheaf. -/
@[sga "4 V 1.7.1" "Case A′ = u⁻¹A"]
theorem isFlat_inverseImageModules_of_isFlat
    (hG : SheafOfModules.IsFlat (O := Y.O) G) :
    SheafOfModules.IsFlat (O := inverseImageStructureCommRingSheaf f)
      ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) := by
  have : f.toToposHom.inverseImage.IsLeftAdjoint := ⟨_, ⟨f.toToposHom.adj⟩⟩
  have : PreservesFiniteLimits f.toToposHom.inverseImage := f.toToposHom.preservesFiniteLimits
  have : f.toToposHom.inverseImage.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_isLeftAdjoint _
  exact isFlat_pullbackModuleObj_of_isFlat f.toToposHom.inverseImage Y.O G hG

/-- The pullback of a flat sheaf of modules along a morphism of ringed topoi is flat. -/
@[stacks 05VD "ringed topoi",
  sga "4 V 8.2.9",
  sga "4 V 1.7.1"]
theorem isFlat_pullbackModules (hG : SheafOfModules.IsFlat (O := Y.O) G) :
    SheafOfModules.IsFlat (O := X.O) ((f.pullbackModules).obj G) :=
  isFlat_pullbackModules_of_isFlat_inverseImageModules f G
    (isFlat_inverseImageModules_of_isFlat f G hG)

end DCAG.Sheaves.RingedToposModules

end
