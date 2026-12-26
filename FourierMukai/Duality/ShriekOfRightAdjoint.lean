/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.Basic

/-!
# The functor `f^!` from an arbitrary right adjoint

Let `f = p ∘ j` be a Nagata compactification of a morphism of algebraic spaces.  The functor `f^!`
is `Lj^* ∘ p^×` with `p^×` right adjoint to `Rp_*` on `D_qc`; by the uniqueness of right adjoints,
any right adjoint of `Rp_*` gives it.

## Main definitions

* `FourierMukai.Duality.rightAdjointCompPullQcIso`: the isomorphism `Lj^* ∘ R ≅ f^!` for a
  right adjoint `R` of `Rp_*`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Section 2.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

namespace FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-- For a Nagata compactification `f = p ∘ j` and a right adjoint `R` of `Rp_*` on `D_qc`, the
functor `Lj^* ∘ R` is isomorphic to `f^!`. -/
def rightAdjointCompPullQcIso (c : Compactification f) (hX : IsNoetherianSpace hZ X)
    {hqc : IsQuasiCompact B S hS c.p.hom} {hqs : IsQuasiSeparated B S hS c.p.hom}
    {R : (Dqc X).FullSubcategory ⥤ (Dqc c.space).FullSubcategory} (adj : pushQc c.p hqc hqs ⊣ R) :
    R ⋙ pullQc c.j ≅ upperShriek c hX.1 hX.2.1 :=
  Functor.isoWhiskerRight (adj.rightAdjointUniq (upperTimesAdj c.p (c.isQcqsHom_p hX.1 hX.2.1))) _

end FourierMukai.Duality
