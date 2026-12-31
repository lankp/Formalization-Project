/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigFppfStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Global functions on a big fppf site

## Main definitions

* `AlgebraicGeometry.BigFppfSite.lineObject`: the affine line as an object of the site.
* `AlgebraicGeometry.BigFppfSite.globalSectionsIsoYoneda`: it represents `T ↦ Γ(T, 𝒪_T)`.

## Main results

* `AlgebraicGeometry.BigFppfSite.isSheaf_globalSections`: the presheaf `T ↦ Γ(T, 𝒪_T)` is a sheaf of
  sets.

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

/-- The affine line as an object of a big fppf site. -/
noncomputable def lineObject (B : BigFppfSite.{u}) : B.Schemes :=
  B.obj (contains_affineLineOverInt B)

/-- The morphisms to the affine line in the site are the morphisms of schemes. -/
noncomputable def inclusionHomEquiv (B : BigFppfSite.{u}) (Z : B.Schemes) :
    (B.inclusion.obj Z ⟶ DCAG.Sites.affineLineOverInt.{u}) ≃ (Z ⟶ lineObject B) where
  toFun g := B.inclusion.preimage (Y := lineObject B) g
  invFun f := B.inclusion.map f
  left_inv _ := Functor.map_preimage _ _
  right_inv _ := Functor.preimage_map _

/-- The affine line represents the presheaf of global functions on a big fppf site. See also
[EGA, I 3.3.15], [EGA, II 1.7.13], [SGA, 3 I 4.3.1]. -/
noncomputable def globalSectionsIsoYoneda (B : BigFppfSite.{u}) :
    B.inclusion.op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat ≅ yoneda.obj (lineObject B) :=
  Functor.isoWhiskerLeft B.inclusion.op DCAG.Sites.globalSectionsIsoYoneda.{u} ≪≫
    NatIso.ofComponents (fun Z ↦ Equiv.toIso (inclusionHomEquiv B Z.unop))
      (by
        intro Z Z' h
        ext g
        apply B.inclusion.map_injective
        change B.inclusion.map (B.inclusion.preimage (Y := lineObject B)
            (B.inclusion.map h.unop ≫ g)) =
          B.inclusion.map (h.unop ≫ B.inclusion.preimage (Y := lineObject B) g)
        rw [Functor.map_preimage, Functor.map_comp]
        exact congrArg (fun k ↦ B.inclusion.map h.unop ≫ k)
          (Functor.map_preimage B.inclusion (Y := lineObject B) g).symm)

/-- The presheaf of global functions on a big fppf site is a sheaf of sets. -/
theorem isSheaf_globalSections (B : BigFppfSite.{u}) :
    Presieve.IsSheaf B.topology (B.inclusion.op ⋙ Scheme.Γ.{u} ⋙ forget CommRingCat) := by
  let _ : B.topology.Subcanonical := BigFppfSite.subcanonical_topology B
  rw [← isSheaf_iff_isSheaf_of_type,
    Presheaf.isSheaf_of_iso_iff (globalSectionsIsoYoneda B), isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

end BigFppfSite

end AlgebraicGeometry
