/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.AlgebraicGeometry.Cohomology.HypercohomologySpectralSequence.Convergence
public import StacksFrontier.AlgebraicGeometry.DerivedGlobalSections

/-!
# Right derived functors of global sections on a scheme

For a scheme $X$, AxiomMath has two models of derived global sections with values in
$D(\Gamma(X, \mathcal{O}_X))$: any right derived functor $R\Gamma$ of the functor of global
sections, as in the hypercohomology spectral sequence
`Stacks.Cohomology.FilteredComplex.hypercohomologySpectralSequence`, and the functor
`AlgebraicGeometry.derivedGlobalSectionsOver` of the canonical morphism
$X \to \operatorname{Spec}(\Gamma(X, \mathcal{O}_X))$.  This file identifies the two.

## Main definitions

* `AlgebraicGeometry.globalSectionsIsoGlobalSectionsOverToSpecΓ`: global sections are the global
  sections over $\operatorname{Spec}(\Gamma(X, \mathcal{O}_X))$.
* `AlgebraicGeometry.rightDerivedGlobalSectionsIsoDerivedGlobalSectionsOver`: a right derived
  functor of global sections is `derivedGlobalSectionsOver X.toSpecΓ`.
* `AlgebraicGeometry.canonicalTruncationRΓIsoDerivedGlobalSectionsOver`: the case of the derived
  global sections of a canonical truncation spectral sequence.

## Implementation notes

The derived categories are the standard model.  The category of modules on a scheme is spelled
`X.Modules` by `derivedGlobalSectionsOver` and
`SheafOfModules (structureSheafRing X.toRingedSpace)` by the spectral sequence; the two agree
definitionally but not for instance search, so the comparison is proved in the first spelling
and specialized to the second.  The right derived functors are compared by
`CategoryTheory.Functor.rightDerivedNatIso` along the isomorphism of the underived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- Global sections of $\mathcal{O}_X$-modules on a scheme is an additive functor: the instance
of AxiomMath for `SheafOfModules.evaluation`, at the spelling `X.Modules` of the category of
modules, where instance search does not find it. -/
instance Scheme.Modules.instAdditiveGlobalSections :
    (Scheme.Modules.globalSections X).Additive :=
  inferInstanceAs (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).Additive

/-- Global sections of $\mathcal{O}_X$-modules are the global sections over
$\operatorname{Spec}(\Gamma(X, \mathcal{O}_X))$ along the canonical morphism: the ring map
$\Gamma(X, \mathcal{O}_X) \cong \Gamma(\operatorname{Spec}(\Gamma(X, \mathcal{O}_X)), \mathcal{O})
\to \Gamma(X, \mathcal{O}_X)$ is the identity. -/
def globalSectionsIsoGlobalSectionsOverToSpecΓ :
    Scheme.Modules.globalSections X ≅ globalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ :=
  have h : ((Scheme.ΓSpecIso (.of Γ(X, ⊤))).inv ≫ X.toSpecΓ.appTop).hom = RingHom.id _ := by
    rw [Scheme.toSpecΓ_appTop]
    exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(X, ⊤)).inv_hom_id
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.globalSections X)
      (ModuleCat.restrictScalarsId' _ h).symm

variable (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (Scheme.Modules.globalSections X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)
  (hα : RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))

/-- Any right derived functor $R\Gamma$ of the functor of global sections of a scheme $X$, with
values in $D(\Gamma(X, \mathcal{O}_X))$, is the functor `derivedGlobalSectionsOver` of the
canonical morphism $X \to \operatorname{Spec}(\Gamma(X, \mathcal{O}_X))$. -/
def rightDerivedGlobalSectionsIsoDerivedGlobalSectionsOver :
    RΓ ≅ derivedGlobalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ :=
  have := hα
  Functor.rightDerivedNatIso RΓ (derivedGlobalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ) α
    (derivedGlobalSectionsOverUnit (A := Γ(X, ⊤)) X.toSpecΓ)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (Stacks.Homology.mapHomotopyCategoryIso
      (globalSectionsIsoGlobalSectionsOverToSpecΓ X) (ComplexShape.up ℤ)) DerivedCategory.Qh)

/-- The derived global sections functor carried by a canonical truncation spectral sequence of
a complex of modules on a scheme $X$, in particular by the hypercohomology spectral sequence, is
the functor `derivedGlobalSectionsOver` of the canonical morphism
$X \to \operatorname{Spec}(\Gamma(X, \mathcal{O}_X))$. -/
def canonicalTruncationRΓIsoDerivedGlobalSectionsOver (L : CochainComplex X.Modules ℤ)
    (T : Stacks.Cohomology.FilteredComplex.CanonicalTruncationSpectralSequence
      X.toRingedSpace L) :
    T.RΓ ≅ derivedGlobalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ :=
  rightDerivedGlobalSectionsIsoDerivedGlobalSectionsOver X T.RΓ T.α T.isRightDerived

end AlgebraicGeometry
