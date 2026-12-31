/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HenselizationUniverse/StrictTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.TensorProduct

/-!
# The strict henselization after a ring map

## Main results

* `DCAG.strictHenselization_tensorProduct_at_induced_prime`: let `q ⊆ S` lie over `p ⊆ R`. Then
  `S^sh` is the strict henselization of `R^sh ⊗_R S` at the prime induced by `R^sh → S^sh`.

## Tags

strict henselization, tensor product, separable algebraic closure, ind-étale, universe

## References

* [StacksProject 08HV](https://stacks.math.columbia.edu/tag/08HV)
* [StacksProject 04GU](https://stacks.math.columbia.edu/tag/04GU)

## Tags

strict henselization, tensor product, separable algebraic closure, ind-étale, universe
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe uR uRp uRsh uS uSq uSsh

namespace DCAG

/-- Let `q ⊆ S` lie over `p ⊆ R`, and let a map of the separable closures of the residue fields be
given. The induced map `R^sh → S^sh` identifies `S^sh` with the strict henselization of
`R^sh ⊗[R] S` at the induced prime. The six rings lie in independent universes. -/
@[stacks 08HV]
theorem strictHenselization_tensorProduct_at_induced_prime
    {R : Type uR} {Rp : Type uRp} {Rsh : Type uRsh}
    {S : Type uS} {Sq : Type uSq} {Ssh : Type uSsh}
    [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [CommRing Rp] [IsLocalRing Rp] [Algebra R Rp] [IsLocalization.AtPrime Rp p]
    [CommRing Sq] [IsLocalRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q]
    [Algebra R Sq] [Algebra Rp Sq] [IsScalarTower R S Sq] [IsScalarTower R Rp Sq]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rp Rsh]
    [IsScalarTower R Rp Rsh]
    [Algebra (ResidueField Rp) (ResidueField Rsh)]
    [IsSepClosure (ResidueField Rp) (ResidueField Rsh)]
    [IsHenselization Rp (ResidueField Rsh) Rsh]
    [CommRing Ssh] [IsLocalRing Ssh] [Algebra R Ssh] [Algebra S Ssh] [Algebra Rp Ssh]
    [Algebra Sq Ssh] [IsScalarTower R S Ssh] [IsScalarTower S Sq Ssh]
    [IsScalarTower R Rp Ssh] [IsScalarTower Rp Sq Ssh]
    [Algebra (ResidueField Sq) (ResidueField Ssh)]
    [IsSepClosure (ResidueField Sq) (ResidueField Ssh)]
    [IsHenselization Sq (ResidueField Ssh) Ssh]
    (phi : ResidueField Rsh →+* ResidueField Ssh)
    (hphi : phi.comp ((residue Rsh).comp (algebraMap R Rsh)) =
      (residue Ssh).comp (algebraMap R Ssh)) :
    ∃ f : Rsh →ₐ[R] Ssh,
      IsLocalHom f ∧
      (residue Ssh).comp f.toRingHom = phi.comp (residue Rsh) ∧
      (∀ f' : Rsh →ₐ[R] Ssh, IsLocalHom f' →
        (residue Ssh).comp f'.toRingHom = phi.comp (residue Rsh) → f' = f) ∧
      (let g : Rsh ⊗[R] S →ₐ[R] Ssh :=
        Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom R S Ssh)
          (fun _ _ ↦ Commute.all _ _)
      ∃ (Q : Ideal (Rsh ⊗[R] S)) (_hQ : Q.IsPrime),
        Q.comap (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := Rsh) (B := S)) =
            maximalIdeal Rsh ∧
        Q.comap (Algebra.TensorProduct.includeRight (R := R) (A := Rsh) (B := S)).toRingHom = q ∧
        Q = (maximalIdeal Ssh).comap g.toRingHom ∧
        ∃ alg : Algebra (Localization.AtPrime Q) Ssh,
          letI : Algebra (Localization.AtPrime Q) Ssh := alg
          ∃ _ : IsLocalHom (algebraMap (Localization.AtPrime Q) Ssh),
            ∃ algRes : Algebra (ResidueField (Localization.AtPrime Q)) (ResidueField Ssh),
              letI : Algebra (ResidueField (Localization.AtPrime Q)) (ResidueField Ssh) := algRes
              IsSepClosure (ResidueField (Localization.AtPrime Q)) (ResidueField Ssh) ∧
                IsHenselization (Localization.AtPrime Q) (ResidueField Ssh) Ssh ∧
                (∀ x : Localization.AtPrime Q,
                  algebraMap (ResidueField (Localization.AtPrime Q)) (ResidueField Ssh)
                      (residue (Localization.AtPrime Q) x) =
                    residue Ssh (algebraMap (Localization.AtPrime Q) Ssh x)) ∧
                (algebraMap (Localization.AtPrime Q) Ssh).comp
                    (algebraMap (Rsh ⊗[R] S) (Localization.AtPrime Q)) = g.toRingHom) := by
  have hRp : phi.comp ((residue Rsh).comp (algebraMap Rp Rsh)) =
      (residue Ssh).comp (algebraMap Rp Ssh) :=
    IsLocalization.ringHom_ext p.primeCompl <| by
      simpa only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] using hphi
  have : HenselianLocalRing Ssh := IsHenselization.henselian (R := Sq) (L := ResidueField Ssh)
  obtain ⟨fRp, ⟨hf, hfres⟩, hu⟩ :=
    existsUnique_isLocalHom_comp_residue_of_indEtale (A := Rp) (B := Rsh) (C := Ssh)
      (indEtale_of_isHenselization (R := Rp) (ResidueField Rsh) (Rh := Rsh)) phi hRp
  have hfR : IsLocalHom (fRp.restrictScalars R) := ⟨hf.map_nonunit⟩
  refine ⟨fRp.restrictScalars R, hfR, hfres, fun f' hf' hf'res ↦ ?_, ?_⟩
  · have hbase : f'.toRingHom.comp (algebraMap Rp Rsh) = algebraMap Rp Ssh :=
      IsLocalization.ringHom_ext p.primeCompl <| RingHom.ext fun x ↦ by
        simp [← IsScalarTower.algebraMap_apply]
    exact AlgHom.ext fun x ↦ AlgHom.congr_fun
      (hu { f'.toRingHom with commutes' := RingHom.congr_fun hbase } ⟨⟨hf'.map_nonunit⟩, hf'res⟩) x
  · obtain ⟨Q, hQ, hl, hr, hQdef, alg, hloc, algRes, hhens, hsep, hcomp⟩ :=
      exists_isHenselization_localization_tensorProduct p q (Rp := Rp) (Sq := Sq)
        (Lr := ResidueField Rsh) (Ls := ResidueField Ssh) (fRp.restrictScalars R) hfR
    let := alg
    let := algRes
    let := hhens
    obtain ⟨algRes', hhens', hsep', hres⟩ := IsHenselization.exists_residueFieldAlgebra
      (R := Localization.AtPrime Q) (L := ResidueField Ssh) (Rh := Ssh)
    exact ⟨Q, hQ, hl, hr, hQdef, alg, hloc, algRes', hsep' (hsep inferInstance), hhens',
      hres, hcomp⟩

end DCAG
