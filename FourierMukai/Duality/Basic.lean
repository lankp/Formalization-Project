/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.Functors
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre
import FourierMukai.Statements.Notions
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration

/-!
# The functors of GL26 §2.4 over algebraic spaces: `(Sp/S)_{Noeth,sep,fp}`, `f^×`, `f^!`

Guisado Villalgordo–Lank (GL26), §2.4 (`sec:duality`), subsections `sec:duality_2cats` and
`sec:duality_functors`:

* the category `(Sp/S)_{Noeth,sep,fp}`: Noetherian algebraic spaces and separated morphisms of
  finite presentation (`IsNoethSepFpHom`);
* a **Nagata compactification** `f = p ∘ j` of a morphism `f`: `j` an open immersion, `p`
  proper (`Compactification`);
* **`f^×`**, the right adjoint of `Rf_* : D_qc(Y) ⥤ D_qc(X)` (`upperTimes`, with the
  adjunction `upperTimesAdj`), for `f` a quasi-compact quasi-separated morphism between
  quasi-compact quasi-separated spaces (Stacks 0E55,
  `AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`);
* the pseudofunctoriality isomorphism **`δ(f,g) : (g ∘ f)^× ≅ f^× ∘ g^×`** (`upperTimesCompIso`);
* **`f^! := Lj^* ∘ p^×`** for a compactification `f = p ∘ j` (`upperShriek`).

The definitions other than `IsNoethSepFpHom` and `upperTimesCompIso` are in
`FourierMukai/Duality/Defs.lean`.

## Rendering

* **The 2-category.**  GL26's `Sp/S` is a `(2,1)`-category whose 2-morphisms are invertible
  (Stacks 003S); for algebraic spaces, i.e. sheaves of sets, the 2-morphisms between two
  1-morphisms are identities, and the category of AxiomMath's `AlgebraicSpaces B S hS`
  (Stacks 025Y) is the underlying 1-category.  `(Sp/S)_{Noeth,sep,fp}` is rendered by the
  property `IsNoethSepFpHom f` of a morphism (source and target Noetherian, `f` separated and of
  finite presentation).
* **`f^!` depends on the chosen compactification.**  GL26 defines `f^!` by Neeman's
  Construction 9.4: "if `f = p ∘ j` is a Nagata compactification, then `f^! := Lj^* ∘ p^×`".
  Here `upperShriek c` is that functor for the compactification `c`; that it does not depend on
  `c` up to isomorphism is proved in `FourierMukai/Duality/Domination.lean`
  (`nonempty_upperShriek_iso`, following Neeman's Construction 9.4).  The statements of
  `FourierMukai/Duality/` are made for *every* compactification, which is the strongest reading.
  Existence of a compactification is Nagata's theorem for algebraic spaces (Stacks 0F4D,
  AxiomMath's `hasCompactification_of_isSeparated_of_isFiniteType`); it is not needed for the
  statements here, which quantify over compactifications.
* **Domains.**  `f^×` and `f^!` are functors `D_qc(X) ⥤ D_qc(Y)` between the full subcategories
  `(Dqc X).FullSubcategory` of `D(𝒪)` (GL26: "on `D_qc`").  `Rf_*` on `D_qc` is
  `AlgebraicSpace.pushQc` (Stacks 08FA (1)), `Lj^*` on `D_qc` is `AlgebraicSpace.pullQc` (Stacks
  08F4).
* `f^×` is Mathlib's `Functor.rightAdjoint` of `Rf_*` under the `IsLeftAdjoint` instance given by
  Stacks 0E55; this is AxiomMath's definition of the twisted inverse image
  (`quasicoherentDerivedRightAdjoint`, `twistedInverseImage`). Any right adjoint is uniquely
  isomorphic to it (`Adjunction.rightAdjointUniq`).

## Implementation notes

The definitions use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward` and
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact` (the source of a quasi-compact
morphism to a quasi-compact space is quasi-compact).  Separated morphisms are quasi-separated
(`isQuasiSeparated_of_isSeparated`, Stacks 03KK), and a quasi-separated morphism into a
quasi-separated space has quasi-separated source (`isAbsolutelyQuasiSeparated_of_isQuasiSeparated`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### Quasi-compact quasi-separated morphisms between qcqs spaces -/

/-! ### The category `(Sp/S)_{Noeth,sep,fp}` -/

/-- **A 1-morphism of `(Sp/S)_{Noeth,sep,fp}`** (GL26 `sec:duality_2cats`): source and target
are Noetherian algebraic spaces (Stacks 03EA) and `f` is separated (Stacks 03HL) and of finite
presentation (Stacks 03XF, 06G4). -/
structure IsNoethSepFpHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Prop where
  noetherian_source : IsNoetherianSpace hZ X
  noetherian_target : IsNoetherianSpace hZ Y
  separated : IsSeparated B S hS f.hom
  finitePresentation : IsFinitePresentation B S hS f.hom

variable {hZ} in
/-- A 1-morphism of `(Sp/S)_{Noeth,sep,fp}` satisfies the hypotheses of Stacks 0E55. -/
theorem IsNoethSepFpHom.isQcqsHom {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    (hf : IsNoethSepFpHom hZ f) : IsQcqsHom hZ f :=
  ⟨hf.noetherian_source.1, hf.noetherian_source.2.1, hf.noetherian_target.2.1,
    hf.finitePresentation.2.1, hf.finitePresentation.2.2⟩

/-! ### Nagata compactifications -/

variable {hZ} in
/-- The proper part `p : Y' ⟶ X` of a compactification satisfies the hypotheses of Stacks 0E55
when `X` is quasi-compact and quasi-separated: `p` is quasi-compact (it is of finite type) and
quasi-separated (it is separated, Stacks 03KK), so `Y'` is quasi-compact
(`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact`) and quasi-separated. -/
theorem Compactification.isQcqsHom_p
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    IsQcqsHom hZ c.p :=
  have hpqs : IsQuasiSeparated B S hS c.p.hom :=
    isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1
  ⟨(AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS) X.2 hXqc c.p.hom
    c.isProper_p.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ c.space.2 hXqs hpqs, hXqs,
    c.isProper_p.2.1.2, hpqs⟩

end FourierMukai.Duality
