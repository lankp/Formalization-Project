/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Fans.Basic
public import SchemeTheory.ToricSchemes.Variety.Basic
import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# Affine toric varieties

For a commutative monoid `S` the spectrum of $k[S]$ is a monoid scheme over `k`.  A homomorphism
from `S` to a lattice `M` gives a homomorphism of monoid schemes from the split torus with character
lattice `M` to it, and so an action of the torus.  If the homomorphism is an open immersion and
$k[S]$ is normal and of finite type, this is a toric variety.

## Main definitions

* `DCAG.Toric.monoidScheme`: the spectrum of $k[S]$.
* `DCAG.Toric.monoidSchemeMap`: the homomorphism from the torus.

## Main results

* `DCAG.Toric.isToricVariety_monoidSchemeMap`: affine toric varieties.

## References

* [David A. Cox, John B. Little and Henry K. Schenck, *Toric varieties*, 1.3]

## Tags

affine toric variety, monoid algebra
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable (k : Type u) [Field k]

/-- The spectrum of the monoid algebra $k[S]$ as a scheme over `k`.  It is a monoid object, by the
bialgebra structure of $k[S]$. -/
noncomputable abbrev monoidScheme (S : Type u) [AddCommMonoid S] : Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k S))).asOver (Spec (.of k))

variable {S : Type u} [AddCommMonoid S] {M : Type u} [AddCommGroup M]

/-- The homomorphism of monoid schemes from the split torus with character lattice `M` to the
spectrum of $k[S]$ that is given by a homomorphism from `S` to `M`. -/
noncomputable def monoidSchemeMap (f : S →+ M) : splitTorus k M ⟶ monoidScheme k S :=
  ((bialgSpec (.of k)).map
    (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k f)).op).hom

theorem monoidSchemeMap_left (f : S →+ M) : (monoidSchemeMap k f).left =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f).toRingHom) :=
  rfl

instance isMonHom_monoidSchemeMap (f : S →+ M) : IsMonHom (monoidSchemeMap k f) :=
  inferInstanceAs (IsMonHom ((bialgSpec (.of k)).map
    (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k f)).op).hom)

/-- The action of the split torus on the spectrum of $k[S]$ that is given by a homomorphism from `S`
to its character lattice and the multiplication of the monoid scheme. -/
noncomputable abbrev monoidSchemeAction (f : S →+ M) :
    ModObj (splitTorus k M) (monoidScheme k S) :=
  letI := ModObj.regular (monoidScheme k S)
  Mod.scalarRestriction (monoidSchemeMap k f) (monoidScheme k S)

/-- **Affine toric varieties.**  Let `S` be a finitely generated commutative monoid with a
homomorphism to `M` that induces an open immersion of the torus into the spectrum of $k[S]$.  If
$k[S]$ is an integrally closed domain, then its spectrum is a toric variety. -/
theorem isToricVariety_monoidSchemeMap [AddMonoid.FG S] [IsDomain (AddMonoidAlgebra k S)]
    [IsIntegrallyClosed (AddMonoidAlgebra k S)] (f : S →+ M)
    [IsOpenImmersion (monoidSchemeMap k f).left] :
    letI := monoidSchemeAction k f
    IsToricVariety (monoidSchemeMap k f) := by
  let := monoidSchemeAction k f
  have h1 : IsNormal (Spec (.of (AddMonoidAlgebra k S))) :=
    isNormal_spec_iff.2 (IsNormalRing.of_isIntegrallyClosed _)
  have h2 : ModObj.smul (M := splitTorus k M) (X := monoidScheme k S) =
    monoidSchemeMap k f ▷ monoidScheme k S ≫ μ := rfl
  exact
    { toIsIntegral := inferInstanceAs (IsIntegral (Spec (.of (AddMonoidAlgebra k S))))
      toIsSeparated := inferInstanceAs (IsSeparated (Spec.map _))
      toLocallyOfFiniteType := locallyOfFiniteType_specOverSpec
      toQuasiCompact := inferInstanceAs (QuasiCompact (Spec.map _))
      toIsNormal := h1
      toIsOpenImmersion := inferInstance
      mul_comp := by
        rw [h2, IsMonHom.mul_hom, tensorHom_def', Category.assoc] }

end DCAG.Toric
