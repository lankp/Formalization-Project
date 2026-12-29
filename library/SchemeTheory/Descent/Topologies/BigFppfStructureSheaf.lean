/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigFppfStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf

/-!
# The structure sheaf of a big fppf site

The presheaf of rings `T ↦ Γ(T, 𝒪_T)` is a sheaf on a chosen big fppf site, and on its
localization at an object `S`.

## Main definitions

* `AlgebraicGeometry.BigFppfSite.lineObject`: the affine line as an object of the site.

## Main results

* `AlgebraicGeometry.contains_affineLineOverInt`: the affine line is an object of every big
  fppf site.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 04HS](https://stacks.math.columbia.edu/tag/04HS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-- The affine line is an object of every big fppf site. -/
theorem contains_affineLineOverInt (B : BigFppfSite.{u}) :
    B.Contains DCAG.Sites.affineLineOverInt.{u} := by
  have hZ : (Spec (CommRingCat.of (ULift.{u} ℤ))).size < B.cutoff := by
    rw [Scheme.size_Spec]
    simpa using B.aleph0_lt_cutoff
  exact Scheme.size_Spec_lt_of_finiteType B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
    (ULift.{u} ℤ) (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)) hZ

namespace BigFppfSite

/-- The affine line, as an object of a big fppf site. Its functor of points on the site is the
presheaf of global functions. -/
noncomputable def lineObject (B : BigFppfSite.{u}) : B.Schemes :=
  B.obj (contains_affineLineOverInt B)

/-- Full faithfulness of a site's inclusion, as an equivalence between the morphisms of the site
into the affine line and the morphisms of schemes into the affine line. -/
noncomputable def inclusionHomEquiv (B : BigFppfSite.{u}) (Z : B.Schemes) :
    (B.inclusion.obj Z ⟶ DCAG.Sites.affineLineOverInt.{u}) ≃ (Z ⟶ lineObject B) where
  toFun g := B.inclusion.preimage (Y := lineObject B) g
  invFun f := B.inclusion.map f
  left_inv _ := Functor.map_preimage _ _
  right_inv _ := Functor.preimage_map _

/-- The presheaf of global functions on a big fppf site is represented by the affine line. -/
@[ega "I 3.3.15" "special case", ega "II 1.7.13" "partial", sga "3 I 4.3.1" "special case"]
noncomputable def globalSectionsIsoYoneda (B : BigFppfSite.{u}) :
    B.inclusion.op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat ≅ yoneda.obj (lineObject B) :=
  Functor.isoWhiskerLeft B.inclusion.op DCAG.Sites.globalSectionsIsoYoneda.{u} ≪≫
    NatIso.ofComponents (fun Z => Equiv.toIso (inclusionHomEquiv B Z.unop))
      (by
        intro Z Z' h
        ext g
        apply B.inclusion.map_injective
        change B.inclusion.map (B.inclusion.preimage (Y := lineObject B)
            (B.inclusion.map h.unop ≫ g)) =
          B.inclusion.map (h.unop ≫ B.inclusion.preimage (Y := lineObject B) g)
        rw [Functor.map_preimage, Functor.map_comp]
        exact congrArg (fun k => B.inclusion.map h.unop ≫ k)
          (Functor.map_preimage B.inclusion (Y := lineObject B) g).symm)

/-- Global functions are a sheaf of types on a big fppf site. -/
theorem isSheaf_globalSections (B : BigFppfSite.{u}) :
    Presieve.IsSheaf B.topology (B.inclusion.op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat) := by
  let _ : B.topology.Subcanonical := BigFppfSite.subcanonical_topology B
  rw [← isSheaf_iff_isSheaf_of_type,
    Presheaf.isSheaf_of_iso_iff (globalSectionsIsoYoneda B), isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

end BigFppfSite

end AlgebraicGeometry

end
