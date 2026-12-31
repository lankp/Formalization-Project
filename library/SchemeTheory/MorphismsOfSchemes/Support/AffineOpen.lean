/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/AffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Support
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.Divisors.Meromorphic.AffineSections

/-!
# The support of a quasi-coherent module over an affine open

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_support_sections_iff_mem_supp`: a point `x` of an affine
  open `U` lies in `Supp ℱ` if and only if its prime lies in `Supp Γ(U, ℱ)`.

## References

* [Stacks Project, Tag 056I](https://stacks.math.columbia.edu/tag/056I)
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.tilde CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `ℱ` be quasi-coherent and `U` an affine open. A point `x` of `U` lies in `Supp ℱ` if and
only if its prime lies in the support of the `Γ(X, U)`-module `Γ(U, ℱ)` ([Stacks, Tag 056I]). -/
@[stacks 056I]
lemma mem_support_sections_iff_mem_supp {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    U.2.primeIdealOf ⟨x, hx⟩ ∈ Module.support Γ(X, U.1) Γ(F, U.1) ↔
      x ∈ SheafOfModules.supp F := by
  let A := Γ(X, U.1)
  let f := U.2.fromSpec
  let : IsOpenImmersion f := U.2.isOpenImmersion_fromSpec
  let y := U.2.primeIdealOf ⟨x, hx⟩
  let G := F.restrict f
  let M := ModuleCat.of A Γ(G, ⊤)
  let e := affineSectionsLinearEquiv F U.2
  let t := ModuleCat.Hom.hom (AlgebraicGeometry.tilde.toStalk M y)
  let : IsLocalizedModule y.asIdeal.primeCompl t :=
    instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk M y
  let : IsLocalizedModule y.asIdeal.primeCompl (t ∘ₗ e.symm.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right y.asIdeal.primeCompl t e.symm
  let localIso := IsLocalizedModule.iso y.asIdeal.primeCompl
    (t ∘ₗ e.symm.toLinearMap)
  let : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor f F
  let : IsIso G.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G
  let quasiIso :=
    ((Scheme.Modules.toPresheaf (Spec A) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).mapIso
      (asIso G.fromTildeΓ))
  have hxy : f y = x := U.2.fromSpec_primeIdealOf ⟨x, hx⟩
  let castIso := eqToIso (congrArg (fun z : X ↦
    (TopCat.Presheaf.stalkFunctor Ab.{u} z).obj ((Scheme.Modules.toPresheaf X).obj F)) hxy)
  let restrictionIso := (Scheme.Modules.restrictStalkNatIso f y).app F
  let stalkEquiv := quasiIso.addCommGroupIsoToAddEquiv.trans
    (restrictionIso.addCommGroupIsoToAddEquiv.trans castIso.addCommGroupIsoToAddEquiv)
  rw [Module.mem_support_iff]
  refine Iff.trans ?_ (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).symm
  exact (localIso.toAddEquiv.trans stalkEquiv).toEquiv.nontrivial_congr

end AlgebraicGeometry.Scheme.Modules
