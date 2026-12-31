/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/EtaleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact

/-!
# Sections of pullbacks along étale morphisms

For an étale morphism `g : D ⟶ C` and an étale chart `U` of `D`, the sections of `g^*M` over `U`
are those of `M` over the composition `U ⟶ C`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect`: the section of `M` given by a section
  of `g^*M`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.ModulePullbackCompIsoEtaleRestriction`: the
  comparison of iterated pullbacks along étale morphisms commutes with this identification.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.EtaleRestrictionComp`: the same for two given étale
  morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A C D P Q R : AlgebraicSpaces B S hS}

/-- Postcomposition of charts along equal morphisms gives equal charts. -/
theorem smallEtalePostcomp_obj_congr {k l : D ⟶ C} (hk : IsEtale B S hS k.hom)
    (hl : IsEtale B S hS l.hom) (hkl : k = l) (U : SmallEtale B S hS D.1) :
    (smallEtalePostcomp B S hS k hk).obj U = (smallEtalePostcomp B S hS l hl).obj U := by
  subst hkl
  rfl

/-- A section of the inverse image `g^*M` of a module along an étale morphism `g`, over a chart
`U`, read as a section of `M` over the composite chart. -/
def etaleSect (g : D ⟶ C) (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS g).obj M).val.obj (.op U)) :
    M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U)) :=
  ((modulePullbackIsoEtaleModulePullback B S hS g hg).hom.app M).val.app (.op U) m

/-- Reading sections of an inverse image along an étale morphism commutes with the transport along
an equality of morphisms: the transport of the section is the restriction of the read section along
the equality of the two composite charts. -/
theorem etaleSect_eqToHom {k l : D ⟶ C} (hk : IsEtale B S hS k.hom)
    (hl : IsEtale B S hS l.hom) (hkl : k = l) (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS k).obj M).val.obj (.op U)) :
    etaleSect B S hS l hl M U
        ((eqToHom (congrArg (fun r : D ⟶ C ↦ (modulePullback B S hS r).obj M) hkl)).val.app
          (.op U) m) =
      eqToHom (congrArg (fun V : SmallEtale B S hS C.1 ↦ M.val.presheaf.obj (.op V))
          (smallEtalePostcomp_obj_congr B S hS hk hl hkl U)) (etaleSect B S hS k hk M U m) := by
  subst hkl
  rfl

/-- The compatibility of the comparison `modulePullbackCompIso` of inverse images along a composite
([Stacks, Tag 03LU]) with étale restriction: for étale `h` and `g`, a section of the iterated
inverse image, read through the comparison as a section of the inverse image along the composite and
then as a section over the composite chart, is that section read over the two charts in turn. -/
structure ModulePullbackCompIsoEtaleRestriction (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : Prop where
  /-- Reading a section of an iterated inverse image through the comparison `modulePullbackCompIso`
  is reading it over the two charts in turn. -/
  comp_app : ∀ {C A D : AlgebraicSpaces B S hS} (h : D ⟶ A) (g : A ⟶ C)
      (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
      (hhg : IsEtale B S hS (h ≫ g).hom) (M : Modules.{u, u} B S hS C.1 C.2)
      (U : SmallEtale B S hS D.1)
      (m : ((modulePullback B S hS h).obj ((modulePullback B S hS g).obj M)).val.obj (.op U)),
    etaleSect B S hS (h ≫ g) hhg M U
        (((modulePullbackCompIso B S hS h g).hom.app M).val.app (.op U) m) =
      etaleSect B S hS g hg M ((smallEtalePostcomp B S hS h hh).obj U)
        (etaleSect B S hS h hh ((modulePullback B S hS g).obj M) U m)

/-- The compatibility of the comparison `modulePullbackCompIso` ([Stacks, Tag 03LU]) with étale
restriction at a single composable pair `h`, `g` of étale morphisms: a section of the iterated
inverse image along `h` and `g`, read through the comparison as a section of the inverse image along
`h ≫ g` and then as a section over the composite chart, is that section read over the two charts in
turn. -/
structure EtaleRestrictionComp (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {C' A' D' : AlgebraicSpaces B S hS} (h : D' ⟶ A') (g : A' ⟶ C')
    (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom) : Prop where
  /-- Reading a section of the iterated inverse image along this pair through the comparison
  `modulePullbackCompIso` is reading it over the two charts in turn. -/
  comp_app : ∀ (M : Modules.{u, u} B S hS C'.1 C'.2) (U : SmallEtale B S hS D'.1)
      (m : ((modulePullback B S hS h).obj ((modulePullback B S hS g).obj M)).val.obj (.op U)),
    etaleSect B S hS (h ≫ g) hhg M U
        (((modulePullbackCompIso B S hS h g).hom.app M).val.app (.op U) m) =
      etaleSect B S hS g hg M ((smallEtalePostcomp B S hS h hh).obj U)
        (etaleSect B S hS h hh ((modulePullback B S hS g).obj M) U m)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
