/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyIResolutionExists
public import Preliminaries.DifferentialGradedAlgebra.Module.RightOrthogonalAcyclic
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived Hom functor of a differential graded bimodule

Let `N` be a differential graded `(A, B)`-bimodule. The functor `Hom_B(N, -)` has a right derived
functor `RHom(N, -) : D(B, d) ⥤ D(A, d)`.

## Main definitions

* `DifferentialGradedModule.derivedHomData`: the functor `RHom(N, -)`.
* `DifferentialGradedModule.DerivedHomData.functorIsoDerivedRestriction`: `RHom(B, -)` is the
  restriction of scalars along `A ⟶ B`.

## References

* [Stacks Project, Tag 09LI](https://stacks.math.columbia.edu/tag/09LI)
* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R]

/-- Every differential graded module has a quasi-isomorphism to a module `I` such that
`Hom_{K(A, d)}(N, I) = 0` for all acyclic `N`. -/
theorem exists_quasiIso_rightOrthogonal_acyclic (A : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule.{u, u, u} A) :
    ∃ (I : DifferentialGradedModule.{u, u, u} A) (f : M ⟶ I),
      QuasiIso ((forgetToCochainComplex A).map f) ∧
        (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I) := by
  obtain ⟨I, f, hf, ⟨F⟩⟩ := exists_propertyI_resolution A M
  exact ⟨I, f, hf, rightOrthogonal_acyclic_of_propertyI F⟩

/-- The right derived functor `RHom(N, -) : D(B, d) ⥤ D(A, d)` of `Hom_B(N, -)`. -/
@[stacks 09LI]
def derivedHomData (A B : DifferentialGradedAlgebra R) (N : DifferentialGradedModule B)
    (L : BimoduleStructure A B N) : DerivedHomData A B N L :=
  DerivedHomData.ofResolutions A B N L (exists_quasiIso_rightOrthogonal_acyclic B)

namespace DerivedHomData

section General

variable (A B : DifferentialGradedAlgebra R) (N : DifferentialGradedModule B)
  (L : BimoduleStructure A B N)

/-- If `Hom_B(N, -) : K(B, d) ⥤ D(A, d)` factors through a functor `G` on `D(B, d)`, then
`RHom(N, -)` is `G`. -/
def functorIsoOfFactorization (D : DerivedHomData A B N L)
    {G : (quasiIsomorphisms B).Localization ⥤ (quasiIsomorphisms A).Localization}
    (e : (quasiIsomorphisms B).Q ⋙ G ≅ homToDerivedCategory A B N L) :
    D.functor ≅ G :=
  haveI := D.isRightDerived
  haveI := Functor.isRightDerivedFunctor_of_inverts (quasiIsomorphisms B) G e
  Functor.rightDerivedUnique D.functor G D.comparison e.inv (quasiIsomorphisms B)

end General

end DerivedHomData

section Regular

variable {A B : DifferentialGradedAlgebra R}

/-- The functor `Hom_B(B, -) : K(B, d) ⥤ D(A, d)` factors through the restriction of scalars
`D(B, d) ⥤ D(A, d)`. -/
@[stacks 0BYX "the factorization of derived Hom out of the regular bimodule"]
def regularHomFactorization (φ : A.Hom B) :
    (quasiIsomorphisms B).Q ⋙ derivedRestriction φ ≅
      homToDerivedCategory A B (regularModule B) (regularBimoduleStructure φ) :=
  derivedRestrictionFactorization φ ≪≫
    (Functor.isoWhiskerRight (homHomotopyFunctorRegularIso φ) (quasiIsomorphisms A).Q).symm

namespace DerivedHomData

/-- The functor `RHom(B, -)` is the restriction of scalars along `φ : A ⟶ B`. -/
@[stacks 0BYX "RHom(B, -) is restriction of scalars, for any derived Hom datum"]
def functorIsoDerivedRestriction (φ : A.Hom B)
    (D : DerivedHomData A B (regularModule B) (regularBimoduleStructure φ)) :
    D.functor ≅ derivedRestriction φ :=
  functorIsoOfFactorization A B (regularModule B) (regularBimoduleStructure φ) D
    (regularHomFactorization φ)

end DerivedHomData

end Regular

end DifferentialGradedModule

end
