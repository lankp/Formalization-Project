/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictHenselizationConeBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationLimit
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale

/-!
# The morphisms from the strict henselization to étale neighbourhoods

## Main results

* `AlgebraicGeometry.strictHenselizationCone_π_appTop`: the pullback of a function on an étale
  neighbourhood to the strict henselization is its germ.
* `AlgebraicGeometry.strictHenselizationCone_π_comp_hom_eq`: the morphisms from the strict
  henselization to étale neighbourhoods are morphisms over the scheme.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite IsLocalRing

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The pullback of functions from an affine étale neighbourhood to the strict henselization,
through the limit of the affine étale neighbourhoods. -/
private theorem strictHenselizationIsoAffineLimit_π_appTop_ΓSpecIso
    (a : EtaleNeighborhoodAffineIndex B S hS s) :
    ((strictHenselizationIsoAffineLimit B S hS s).hom ≫
        limit.π (etaleNeighborhoodAffineDiagram B S hS s) a).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ↥(etaleLocalRing B S hS s))).hom =
    (limit.π (etaleNeighborhoodAffineDiagram B S hS s) a).appTop ≫
      (RingEquiv.toCommRingCatIso (etaleNeighborhoodAffineLimitRingEquiv B S hS s)).hom := by
  rw [strictHenselizationIsoAffineLimit, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    DCAG.RelativeSpec.isoSpec_inv_appTop, Scheme.Spec_map, Category.assoc, Category.assoc,
    Scheme.ΓSpecIso_naturality]
  exact congrArg (fun z ↦ Scheme.Hom.appTop
    (limit.π (etaleNeighborhoodAffineDiagram B S hS s) a) ≫ z) (Iso.inv_hom_id_assoc _ _)

/-- The pullback of a function on an affine étale neighbourhood to the strict henselization is its
germ. -/
theorem strictHenselizationCone_π_appTop_affine (a : EtaleNeighborhoodAffineIndex B S hS s)
    (b : Γ((etaleNeighborhoodAffineDiagram B S hS s).obj a, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of ↥(etaleLocalRing B S hS s))).hom.hom
        (((strictHenselizationCone B S hS s).π.app
          ((etaleNeighborhoodAffineInclusion B S hS s).obj a)).appTop.hom b) =
      (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj)
          (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a))).hom b := by
  have h1 : (strictHenselizationCone B S hS s).π.app
      ((etaleNeighborhoodAffineInclusion B S hS s).obj a) =
      (strictHenselizationIsoAffineLimit B S hS s).hom ≫
        limit.π (etaleNeighborhoodAffineDiagram B S hS s) a :=
    strictHenselizationAffineCone_π_app B S hS s a
  have h2 := congrArg (fun f ↦ CommRingCat.Hom.hom f b)
    (strictHenselizationIsoAffineLimit_π_appTop_ΓSpecIso B S hS s a)
  have h3 := congrArg (fun f ↦ RingCat.Hom.hom f b)
    (etaleNeighborhoodAffineLimitSectionsRingCatIso_π_appTop B S hS s a)
  simp only at h2 h3
  rw [h1]
  exact h2.trans h3

/-- The pullback of a function on an étale neighbourhood to the strict henselization is its germ. -/
theorem strictHenselizationCone_π_appTop (V : (geometricPointFiber B S hS s).Elements)
    (b : Γ((etaleNeighborhoodDiagram B S hS s).obj V, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of ↥(etaleLocalRing B S hS s))).hom.hom
        (((strictHenselizationCone B S hS s).π.app V).appTop.hom b) =
      (colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
        (SmallEtale.structureSheaf B S hS).obj) (op V)).hom b := by
  obtain ⟨a, ⟨h⟩⟩ := etaleNeighborhoodAffineIndex_weaklyInitial B S hS s V
  set F := (Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙
    (SmallEtale.structureSheaf B S hS).obj with hF
  have hcone : (strictHenselizationCone B S hS s).π.app
        ((etaleNeighborhoodAffineInclusion B S hS s).obj a) ≫
      (etaleNeighborhoodDiagram B S hS s).map h =
      (strictHenselizationCone B S hS s).π.app V :=
    (strictHenselizationCone B S hS s).w h
  have hb : ((strictHenselizationCone B S hS s).π.app V).appTop.hom b =
      ((strictHenselizationCone B S hS s).π.app
        ((etaleNeighborhoodAffineInclusion B S hS s).obj a)).appTop.hom
          ((F.map (op h)).hom b) :=
    congrArg (fun k ↦ (Scheme.Hom.appTop k).hom b) hcone.symm
  rw [hb]
  exact (strictHenselizationCone_π_appTop_affine B S hS s a ((F.map (op h)).hom b)).trans
    (congrArg (fun f ↦ RingCat.Hom.hom f b) (colimit.w F (op h)))

/-- The pullback of functions from an open neighbourhood `U` of the image of the geometric point to
the strict henselization, by germs. -/
private theorem strictHenselizationCone_π_zariskiNeighborhood_appTop (U : S.Opens)
    (hx : s.hom (closedPoint s.residueField) ∈ U) :
    ((strictHenselizationCone B S hS s).π.app
        (zariskiNeighborhood B S hS s _ rfl ⟨U, hx⟩)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ↥(etaleLocalRing B S hS s))).hom =
    U.topIso.hom ≫ S.presheaf.germ U (s.hom (closedPoint s.residueField)) hx ≫
      CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s) := by
  refine CommRingCat.hom_ext (RingHom.ext fun b ↦ ?_)
  refine (strictHenselizationCone_π_appTop B S hS s _ b).trans ?_
  refine Eq.trans ?_ (structureSheafStalkFromLocalRing_open_germ B S hS s U hx
    ((CommRingCat.Hom.hom U.topIso.hom) b)).symm
  exact congrArg _ (congrArg (fun f ↦ CommRingCat.Hom.hom f b) U.topIso.hom_inv_id).symm

/-- The morphism from the strict henselization to an affine open neighbourhood `U` of the image of
the geometric point, by germs. -/
private theorem strictHenselizationCone_π_zariskiNeighborhood {U : S.Opens} (hU : IsAffineOpen U)
    (hx : s.hom (closedPoint s.residueField) ∈ U) :
    (strictHenselizationCone B S hS s).π.app (zariskiNeighborhood B S hS s _ rfl ⟨U, hx⟩) =
      Spec.map (S.presheaf.germ U (s.hom (closedPoint s.residueField)) hx ≫
        CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)) ≫ hU.isoSpec.inv := by
  have : IsAffine ((etaleNeighborhoodDiagram B S hS s).obj
      (zariskiNeighborhood B S hS s (s.hom (closedPoint s.residueField)) rfl ⟨U, hx⟩)) := hU
  refine ext_of_isAffine (((Iso.eq_comp_inv _).mpr
    (strictHenselizationCone_π_zariskiNeighborhood_appTop B S hS s U hx)).trans ?_)
  change _ = hU.isoSpec.inv.appTop ≫ (Spec.map (S.presheaf.germ U
    (s.hom (closedPoint s.residueField)) hx ≫
      CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s))).appTop
  rw [IsAffineOpen.isoSpec_inv_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  exact Category.assoc _ _ _

/-- The morphism from the strict henselization to `S` as a limit of étale neighbourhoods is
`strictHenselizationToBase`. -/
theorem strictHenselizationConeToBase_eq :
    strictHenselizationConeToBase B S hS s = strictHenselizationToBase B S hS s := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := S)
    (x := s.hom (closedPoint s.residueField)) (U := ⊤) (by trivial)
  have h : strictHenselizationToBase B S hS s =
      Spec.map (S.presheaf.germ U (s.hom (closedPoint s.residueField)) hx ≫
          CommRingCat.ofHom (structureSheafStalkFromLocalRing B S hS s)) ≫
        hU.isoSpec.inv ≫ U.ι := by
    rw [strictHenselizationToBase, ← hU.fromSpecStalk_eq_fromSpecStalk hx,
      IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpec]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun f ↦ f ≫ (hU.isoSpec.inv ≫ U.ι)) (Spec.map_comp _ _).symm)
  refine (strictHenselizationCone_π_comp_hom B S hS s
    (zariskiNeighborhood B S hS s _ rfl ⟨U, hx⟩)).symm.trans ?_
  exact (congrArg (fun f ↦ f ≫ U.ι) (strictHenselizationCone_π_zariskiNeighborhood B S hS s hU
    hx)).trans ((Category.assoc _ _ _).trans h.symm)

/-- The composition of the morphisms from the strict henselization to an étale neighbourhood and
from there to `S` is `strictHenselizationToBase`. -/
theorem strictHenselizationCone_π_comp_hom_eq (V : (geometricPointFiber B S hS s).Elements) :
    (strictHenselizationCone B S hS s).π.app V ≫ B.inclusion.map V.1.obj.hom =
      strictHenselizationToBase B S hS s :=
  (strictHenselizationCone_π_comp_hom B S hS s V).trans
    (strictHenselizationConeToBase_eq B S hS s)

/-- The composition of the morphisms from the strict henselization to an affine étale neighbourhood
and from there to `S` is `strictHenselizationToBase`. -/
theorem strictHenselizationAffineCone_π_comp_hom_eq
    (a : EtaleNeighborhoodAffineIndex B S hS s) :
    (strictHenselizationAffineCone B S hS s).π.app a ≫
        B.inclusion.map ((etaleNeighborhoodAffineInclusion B S hS s).obj a).1.obj.hom =
      strictHenselizationToBase B S hS s :=
  strictHenselizationCone_π_comp_hom_eq B S hS s
    ((etaleNeighborhoodAffineInclusion B S hS s).obj a)

end AlgebraicGeometry
