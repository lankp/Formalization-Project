/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Complex/DifferentialForms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: a part of the file; names of modules.
-/
module
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality

/-!
# Relative differential forms

The graded algebra of relative differential forms of a morphism of schemes, and its
comparison along a commutative square.
-/
@[expose] public section

open CategoryTheory TopologicalSpace SheafOfModules.GradedAlgebra

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X' X S' S : Scheme.{u}}

/-- The algebra `Ω^•_{X/S}` of relative differential forms of a morphism of schemes: the
exterior algebra of its sheaf of relative differentials. -/
noncomputable def relativeDifferentialFormsAlgebra (p : X ⟶ S) :
    SheafOfModules.GradedAlgebra.{u, u} (DCAG.RingedSpace.structureRingSheaf X.toRingedSpace) :=
  Scheme.Modules.exteriorAlgebra (relativeDifferentials p)

/-- The sheaf `Ω^n_{X/S}` of relative differential `n`-forms of a morphism of schemes. -/
noncomputable abbrev relativeDifferentialForms (p : X ⟶ S) (n : ℤ) : X.Modules :=
  (relativeDifferentialFormsAlgebra p).piece n

variable (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)

/-- The canonical homomorphism of sheaves of graded algebras `⋀(f^*Ω_{X/S}) ⟶ ⋀(Ω_{X'/S'})` attached
to a commutative square of schemes: the unique unital homomorphism extending the canonical map
`f^*Ω_{X/S} ⟶ Ω_{X'/S'}` on relative differentials ([Stacks, Tags 0FL5 and 0FLV]). -/
@[stacks 0FLV "canonical graded comparison"]
noncomputable def relativeDifferentialFormsComparison (hcomm : f ≫ p = p' ≫ g) :
    SheafOfModules.GradedAlgebra.UnitalHom
      (Scheme.Modules.exteriorAlgebra
        ((Scheme.Modules.pullback f).obj (relativeDifferentials p)))
      (relativeDifferentialFormsAlgebra p') :=
  (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _).desc _
    (relativeDifferentialsMap f p p' g hcomm ≫
      Scheme.Modules.exteriorGenerator (relativeDifferentials p'))
    ((Scheme.Modules.isExteriorAlgebra_exteriorAlgebra (relativeDifferentials p')).1.comp _)

/-- **Stacks Project, Tags 0FL5 and 0FLV.** If the canonical map on relative differentials of a
commutative square is an isomorphism, then so is the induced comparison of exterior algebras, in
every degree. -/
theorem isIso_relativeDifferentialFormsComparison_app (hcomm : f ≫ p = p' ≫ g)
    (hc : IsIso (relativeDifferentialsMap f p p' g hcomm)) (n : ℤ) :
    IsIso ((relativeDifferentialFormsComparison f p p' g hcomm).app n) :=
  (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra
      ((Scheme.Modules.pullback f).obj (relativeDifferentials p))).isIso_desc_app
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra (relativeDifferentials p'))
    (relativeDifferentialsMap f p p' g hcomm) hc _ n

/-- The canonical map `f^*Ω^n_{X/S} ⟶ Ω^n_{X'/S'}` on relative differential forms attached to a
commutative square of schemes: the isomorphism `f^*(⋀ⁿ Ω_{X/S}) ≅ ⋀ⁿ(f^*Ω_{X/S})` followed by the
degree-`n` component of the comparison of exterior algebras ([Stacks, Tag 07HX]). -/
@[stacks 07HX "the linearized canonical map on differential forms"]
noncomputable def relativeDifferentialFormsMap (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    (Scheme.Modules.pullback f).obj (relativeDifferentialForms p n) ⟶
      relativeDifferentialForms p' n :=
  ((DCAG.PullbackExteriorAlgebra.exteriorAlgebraPullbackIso f.toLRSHom.toShHom
        (relativeDifferentialFormsAlgebra p)
        (Scheme.Modules.exteriorGenerator (relativeDifferentials p))
        (Scheme.Modules.exteriorAlgebra
          ((Scheme.Modules.pullback f).obj (relativeDifferentials p)))
        (Scheme.Modules.exteriorGenerator
          ((Scheme.Modules.pullback f).obj (relativeDifferentials p)))
        (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra (relativeDifferentials p))
        (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _)).app n).hom ≫
    (relativeDifferentialFormsComparison f p p' g hcomm).app n

/-- **Stacks Project, Tags 0FL5 and 0FLV.** If the canonical map on relative differentials of a
commutative square is an isomorphism, then the canonical map `f^*Ω^n_{X/S} ⟶ Ω^n_{X'/S'}` on
relative differential forms is an isomorphism in every degree. -/
theorem isIso_relativeDifferentialFormsMap (hcomm : f ≫ p = p' ≫ g)
    (hc : IsIso (relativeDifferentialsMap f p p' g hcomm)) (n : ℤ) :
    IsIso (relativeDifferentialFormsMap f p p' g hcomm n) :=
  IsIso.comp_isIso' (Iso.isIso_hom _)
    (isIso_relativeDifferentialFormsComparison_app f p p' g hcomm hc n)

end AlgebraicGeometry.Scheme.Hom
