/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/PermanenceOfProperties/FlatnessAndReducedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import SchemeTheory.PropertiesOfSchemes.Normal
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
import Preliminaries.MoreOnAlgebra.Properties.PrincipalOpens.GeometricBranches
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.TranscendentalSeparable
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.PowerSeries.IntegrallyClosed
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.FormalFibres.HenselizationShared
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Permanence under henselization: flatness, smoothness, and reducedness

## References

* [Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)
* [Stacks Project, Tag 07QN](https://stacks.math.columbia.edu/tag/07QN)
* [Stacks Project, Tag 06DH](https://stacks.math.columbia.edu/tag/06DH)
* [Stacks Project, Tag 0ASE](https://stacks.math.columbia.edu/tag/0ASE)
-/

@[expose] public section

/-! ### Flatness -/

section

section

open CategoryTheory IsLocalRing

section

universe u v w

/-- A basis transported along an additive equivalence that is semilinear for an equivalence of
rings. -/
private theorem exists_basis_of_ringEquiv {R R' M M' ι : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (e : R ≃+* R') (l : M ≃+ M')
    (hl : ∀ (r : R) (m : M), l (r • m) = e r • l m) (b : Module.Basis ι R' M') :
    ∃ b' : Module.Basis ι R M, ∀ i, l (b' i) = b i := by
  let : Module R M' := Module.compHom M' e.toRingHom
  let l' : M ≃ₗ[R] M' := { l with map_smul' := hl }
  let b' : Module.Basis ι R M' := b.mapCoeffs e.symm fun c x ↦ by
    change e (e.symm c) • x = c • x
    rw [e.apply_symm_apply]
  refine ⟨b'.map l'.symm, fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.mapCoeffs_apply]
  exact l'.apply_symm_apply (b i)

/-- Let `I` be nilpotent.  Elements of a flat algebra `B` that give a basis of `B / IB` over `A / I`
are a basis of `B` over `A`. -/
private theorem basis_of_flat_nilpotent_idealMap {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I : Ideal A) (hI : IsNilpotent I) {ι : Type w} (x : ι → B)
    (b : Module.Basis ι (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
    (hb : ∀ i, b i = Ideal.Quotient.mk _ (x i)) :
    ∃ b' : Module.Basis ι A B, ∀ i, b' i = x i := by
  let E : (B ⧸ I • (⊤ : Submodule A B)) ≃ₗ[A] (B ⧸ I.map (algebraMap A B)) :=
    (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)) ≪≫ₗ
      (Submodule.Quotient.restrictScalarsEquiv A (I.map (algebraMap A B)))
  obtain ⟨b', hb'⟩ := exists_basis_of_ringEquiv (RingEquiv.refl (A ⧸ I)) E.toAddEquiv
    (fun a y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rfl) b
  have hfun : (I • (⊤ : Submodule A B)).mkQ ∘ x = b' :=
    funext fun i ↦ E.injective ((hb i).symm.trans (hb' i).symm)
  have hbase :=
    (Module.Flat.linearIndependent_and_span_eq_top_mkQ_comp_iff_of_isNilpotent I hI x).mp
      (hfun ▸ ⟨b'.linearIndependent, b'.span_eq⟩)
  refine ⟨Module.Basis.mk hbase.1 hbase.2.ge, fun i ↦ ?_⟩
  exact Module.Basis.mk_apply ..

/-- Let `I ⊆ J` with `J / I` nilpotent. Elements of a flat algebra `B` that give a basis of `B / JB`
over `A / J` give a basis of `B / IB` over `A / I`. -/
private theorem basis_quotient_of_flat_of_nilpotent {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I J : Ideal A) (hIJ : I ≤ J)
    (hnil : IsNilpotent (J.map (Ideal.Quotient.mk I)))
    {ι : Type w} (x : ι → B)
    (b : Module.Basis ι (A ⧸ J) (B ⧸ J.map (algebraMap A B)))
    (hb : ∀ i, b i = Ideal.Quotient.mk _ (x i)) :
    let : Algebra (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    ∃ b' : Module.Basis ι (A ⧸ I) (B ⧸ I.map (algebraMap A B)),
      ∀ i, b' i = Ideal.Quotient.mk _ (x i) := by
  let f := algebraMap A B
  let IA := J.map (Ideal.Quotient.mk I)
  let JB := J.map f
  let IB := IA.map (algebraMap (A ⧸ I) (B ⧸ I.map f))
  let : Algebra (A ⧸ I) (B ⧸ I.map f) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Module.Flat (A ⧸ I) (B ⧸ I.map f) := flat_quotient_map I
  let : Algebra ((A ⧸ I) ⧸ IA) ((B ⧸ I.map f) ⧸ IB) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hIB : IB = JB.map (Ideal.Quotient.mk (I.map f)) := by
    simp only [IB, IA, JB, Ideal.map_map]
    exact congrArg (fun g : A →+* (B ⧸ I.map f) ↦ J.map g)
      (Ideal.quotientMap_comp_mk Ideal.le_comap_map)
  let eA : (A ⧸ I) ⧸ IA ≃+* A ⧸ J := DoubleQuot.quotQuotEquivQuotOfLE hIJ
  let eB : (B ⧸ I.map f) ⧸ IB ≃+* B ⧸ JB :=
    (Ideal.quotEquivOfEq hIB).trans
      (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hIJ))
  obtain ⟨b', hb'⟩ := exists_basis_of_ringEquiv eA eB.toAddEquiv (fun a y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl) b
  refine basis_of_flat_nilpotent_idealMap IA hnil (fun i ↦ Ideal.Quotient.mk (I.map f) (x i)) b'
    fun i ↦ eB.injective ((hb' i).trans ((hb i).trans ?_))
  change _ = DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hIJ)
    (Ideal.quotEquivOfEq hIB (Ideal.Quotient.mk IB (Ideal.Quotient.mk (I.map f) (x i))))
  rw [Ideal.quotEquivOfEq_mk]
  exact (DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk (x i) (Ideal.map_mono hIJ)).symm

end

/-- A flat local map with the maximal ideal generated and equal residue fields is bijective modulo
each power of the maximal ideal. -/
private theorem quotientMap_pow_bijective_of_residueField.{u, w} {R : Type u} {Rh : Type w}
    [CommRing R] [IsLocalRing R] [CommRing Rh] [Algebra R Rh] [HenselianLocalRing Rh]
    [IsLocalHom (algebraMap R Rh)]
    (hRh_res : Function.Bijective (ResidueField.map (algebraMap R Rh)))
    (hRh_flat : Module.Flat R Rh)
    (hRh_max : (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh) (n : ℕ) :
    Function.Bijective
      (⇑(Ideal.quotientMap (Ideal.map (algebraMap R Rh) (maximalIdeal R ^ n)) (algebraMap R Rh)
      Ideal.le_comap_map) : R ⧸ maximalIdeal R ^ n →
      Rh ⧸ Ideal.map (algebraMap R Rh) (maximalIdeal R ^ n)) := by
  have hqres : Function.Bijective
      (Ideal.quotientMap ((maximalIdeal R).map (algebraMap R Rh))
        (algebraMap R Rh) Ideal.le_comap_map) := by
    let e : (Rh ⧸ (maximalIdeal R).map (algebraMap R Rh)) ≃+* ResidueField Rh :=
      Ideal.quotEquivOfEq hRh_max
    have hc (x : ResidueField R) :
        e ((Ideal.quotientMap ((maximalIdeal R).map (algebraMap R Rh))
          (algebraMap R Rh) Ideal.le_comap_map) x) =
          ResidueField.map (algebraMap R Rh) x := by
      induction x using Quotient.inductionOn with
      | _ x => rfl
    exact ⟨fun x y hxy ↦ hRh_res.1 ((hc x).symm.trans ((congrArg e hxy).trans (hc y))),
      fun y ↦ (hRh_res.2 (e y)).imp fun x hx ↦ e.injective ((hc x).trans hx)⟩
  exact quotientMap_pow_bijective_of_flat (maximalIdeal R) hqres n

/-- The images of one family form a basis modulo each power of the maximal ideal. -/
private theorem exists_quotient_pow_basis.{u, t} {R : Type u} {Rsh : Type t} [CommRing R]
    [IsLocalRing R] [CommRing Rsh] [Algebra R Rsh] (hRsh_flat : Module.Flat R Rsh) :
    ∃ (ι : Type t) (x : ι → Rsh), ∀ (n : ℕ),
      ∃
      (b : Module.Basis ι (R ⧸ maximalIdeal R ^ n)
      (Rsh ⧸ Ideal.map (algebraMap R Rsh) (maximalIdeal R ^ n))),
      ∀ (i : ι), (b : ι → Rsh ⧸ Ideal.map (algebraMap R Rsh) (maximalIdeal R ^ n)) i
      = (Ideal.Quotient.mk (Ideal.map (algebraMap R Rsh) (maximalIdeal R ^ n)) : Rsh →
      Rsh ⧸ Ideal.map (algebraMap R Rsh) (maximalIdeal R ^ n)) (x i) := by
  classical
  let m := maximalIdeal R
  let ms := m.map (algebraMap R Rsh)
  let : Algebra (R ⧸ m) (Rsh ⧸ ms) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let b₀ := Module.Basis.ofVectorSpace (R ⧸ m) (Rsh ⧸ ms)
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) (Rsh ⧸ ms)
  choose x hx using fun i : ι ↦
    (Ideal.Quotient.mk_surjective (b₀ i))
  refine ⟨ι, x, ?_⟩
  intro n
  rcases n with _ | n
  · have : Subsingleton (R ⧸ m ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    have : Subsingleton (Rsh ⧸ (m ^ 0).map (algebraMap R Rsh)) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp [Ideal.map_top])
    let : Algebra (R ⧸ m ^ 0)
        (Rsh ⧸ (m ^ 0).map (algebraMap R Rsh)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    exact ⟨default, fun i ↦ Subsingleton.elim _ _⟩
  · let I := m ^ (n + 1)
    have hIJ : I ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero n)
    have hnil : IsNilpotent (m.map (Ideal.Quotient.mk I)) :=
      ⟨n + 1, by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self I⟩
    exact basis_quotient_of_flat_of_nilpotent I m hIJ hnil x b₀ fun i ↦ (hx i).symm

/-- Stacks 07QM. Let `Rh` and `Rsh` be respectively a henselization and a strict
henselization of a local ring `R`, with residue field of `Rsh` identified with a separable
closure `κsep` of the residue field of `R`. Then `R → Rh → Rsh` is faithfully flat, the maximal
ideals are generated by those below them, reduction modulo every power of the maximal ideal is
unchanged by henselization, and the corresponding reduction of `Rsh` has a basis obtained by
reducing one fixed family of elements of `Rsh`. -/
@[stacks 07QM "the proof does not use the identification `_hRsh_res`"]
theorem henselization_faithfullyFlat_and_quotient_basis.{u, v, w, t}
    {R : Type u} {Rh : Type w} {Rsh : Type t} {κsep : Type v}
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [Algebra R Rh] [HenselianLocalRing Rh]
    [IsLocalHom (algebraMap R Rh)]
    [CommRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh] [HenselianLocalRing Rsh]
    [IsLocalHom (algebraMap Rh Rsh)]
    [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep] [IsSepClosed (ResidueField Rsh)]
    (hRh_ind : (CommAlgCat.etale.{w} R).ind.{w} (CommAlgCat.of R Rh))
    (hRh_res : Function.Bijective (ResidueField.map (algebraMap R Rh)))
    (hRsh_ind : (CommAlgCat.etale.{t} R).ind.{t} (CommAlgCat.of R Rsh))
    (_hRsh_res : ∃ e : κsep ≃+* ResidueField Rsh, ∀ x : R,
      e (algebraMap (ResidueField R) κsep (residue R x)) =
        residue Rsh (algebraMap R Rsh x)) :
    Module.FaithfullyFlat R Rh ∧
      Module.FaithfullyFlat Rh Rsh ∧
      (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh ∧
      (maximalIdeal R).map (algebraMap R Rsh) = maximalIdeal Rsh ∧
      (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh ∧
      (∀ n : ℕ, Function.Bijective
        (Ideal.quotientMap ((maximalIdeal R ^ n).map (algebraMap R Rh))
          (algebraMap R Rh) Ideal.le_comap_map)) ∧
      ∃ (ι : Type t) (x : ι → Rsh), ∀ n : ℕ,
        letI : Algebra (R ⧸ maximalIdeal R ^ n)
            (Rsh ⧸ (maximalIdeal R ^ n).map (algebraMap R Rsh)) :=
          Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
        ∃ b : Module.Basis ι (R ⧸ maximalIdeal R ^ n)
            (Rsh ⧸ (maximalIdeal R ^ n).map (algebraMap R Rsh)),
          ∀ i, b i = Ideal.Quotient.mk _ (x i) := by
  have hRh_flat : Module.Flat R Rh := CommAlgCat.flat_of_ind_etale hRh_ind
  have hRsh_flat : Module.Flat R Rsh := CommAlgCat.flat_of_ind_etale hRsh_ind
  have : IsLocalHom (algebraMap R Rsh) := by
    rw [IsScalarTower.algebraMap_eq R Rh Rsh]
    exact RingHom.isLocalHom_comp _ _
  have hRh_max : (maximalIdeal R).map (algebraMap R Rh) = maximalIdeal Rh :=
    CommAlgCat.map_maximalIdeal_of_ind_etale hRh_ind
  have hRsh_max : (maximalIdeal R).map (algebraMap R Rsh) = maximalIdeal Rsh :=
    CommAlgCat.map_maximalIdeal_of_ind_etale hRsh_ind
  have hRhRsh_max : (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh := by
    rw [← hRh_max, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rh Rsh, hRsh_max]
  have : Module.Flat Rh Rsh := CommAlgCat.flat_of_ind_etale_restrictScalars hRh_ind
  refine ⟨Module.FaithfullyFlat.of_flat_of_isLocalHom,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, hRh_max, hRsh_max, hRhRsh_max, ?_, ?_⟩
  · exact quotientMap_pow_bijective_of_residueField hRh_res hRh_flat hRh_max
  · exact exists_quotient_pow_basis hRsh_flat

end

/-! ### Formal étaleness and formal smoothness -/

section

section

section

universe u v

open CategoryTheory Limits IsLocalRing

/-- A filtered colimit of étale algebras is formally unramified. -/
private theorem formallyUnramified_of_ind_etale {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {J : Type u} [SmallCategory J] {pres : ColimitPresentation J ↧S}
    (het : ∀ (i : J), CommAlgCat.etale R (pres.diag.obj i)) : Algebra.FormallyUnramified R S := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI g₁ g₂ hg
  have heq : CommAlgCat.ofHom g₁ = CommAlgCat.ofHom g₂ := by
    apply pres.isColimit.hom_ext
    intro i
    apply CommAlgCat.hom_ext
    apply Algebra.FormallyUnramified.lift_unique I ⟨2, by rw [hI]; rfl⟩
    exact congrArg (fun q ↦ q.comp (pres.ι.app i).hom) hg
  exact congrArg CommAlgCat.Hom.hom heq

/-- A filtered colimit of étale algebras is formally smooth. -/
private theorem formallySmooth_of_ind_etale {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {J : Type u} [SmallCategory J] {pres : ColimitPresentation J ↧S}
    (het : ∀ (i : J), CommAlgCat.etale R (pres.diag.obj i)) : Algebra.FormallySmooth R S := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI g
  have hnil : IsNilpotent I := ⟨2, by rw [hI]; rfl⟩
  have hfe (i : J) : Algebra.FormallyEtale R (pres.diag.obj i) :=
    (Algebra.formallyEtale_iff_etale R _ (het i).2).2 (het i)
  choose f hf using fun i ↦
    Algebra.FormallySmooth.exists_lift I hnil (g.comp (pres.ι.app i).hom)
  let c : Cocone pres.diag :=
    { pt := CommAlgCat.of R B
      ι.app i := CommAlgCat.ofHom (f i)
      ι.naturality i j φ := by
        refine CommAlgCat.hom_ext
          (Algebra.FormallyUnramified.lift_unique (A := pres.diag.obj i) I hnil _ _ ?_)
        change (Ideal.Quotient.mkₐ R I).comp ((f j).comp (pres.diag.map φ).hom) =
          (Ideal.Quotient.mkₐ R I).comp (f i)
        rw [← AlgHom.comp_assoc, hf j, hf i, AlgHom.comp_assoc]
        exact congrArg (fun q ↦ g.comp q)
          (congrArg CommAlgCat.Hom.hom (pres.ι.naturality φ)) }
  refine ⟨(pres.isColimit.desc c).hom, congrArg CommAlgCat.Hom.hom
    (pres.isColimit.hom_ext (f := CommAlgCat.ofHom _) (f' := CommAlgCat.ofHom g)
      fun i ↦ CommAlgCat.hom_ext ?_)⟩
  have hd : (pres.isColimit.desc c).hom.comp (pres.ι.app i).hom = f i :=
    congrArg CommAlgCat.Hom.hom (pres.isColimit.fac c i)
  change ((Ideal.Quotient.mkₐ R I).comp (pres.isColimit.desc c).hom).comp (pres.ι.app i).hom =
    g.comp (pres.ι.app i).hom
  rw [AlgHom.comp_assoc, hd, hf i]

private theorem formallyEtale_of_ind_etale (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (h : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R S)) :
    Algebra.FormallyEtale R S := by
  obtain ⟨J, _, _, pres, het⟩ := h
  rw [Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth]
  exact ⟨formallyUnramified_of_ind_etale het, formallySmooth_of_ind_etale het⟩

/-- A formally étale map to a local ring is formally smooth for the discrete topology on the source
and the maximal-ideal-adic topology on the target. -/
private theorem isFormallySmooth_adic_of_formallyEtale (A B : Type u) [CommRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] (h : Algebra.FormallyEtale A B) :
    letI : TopologicalSpace A := ⊥
    letI : DiscreteTopology A := ⟨rfl⟩
    letI := (maximalIdeal B).adicTopology
    letI : IsTopologicalRing B := (maximalIdeal B).ringFilterBasis.isTopologicalRing
    letI : IsLinearTopology B B := (maximalIdeal B).isLinearTopology
    IsFormallySmooth (algebraMap A B) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let := (maximalIdeal B).adicTopology
  let : IsTopologicalRing B := (maximalIdeal B).ringFilterBasis.isTopologicalRing
  let : IsLinearTopology B B := (maximalIdeal B).isLinearTopology
  change IsFormallySmooth (algebraMap A B)
  apply (isFormallySmooth_of_formallySmooth_and_isAdic_and_iff_discrete _).1
  · exact ⟨maximalIdeal B, rfl⟩
  · exact RingHom.FormallySmooth.toAlgebra <|
      RingHom.formallySmooth_algebraMap.mpr
        (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp h).2
  · fun_prop

/-- The maps from a local ring to its henselization, from its henselization to its strict
henselization, and from the original ring to its strict henselization are formally étale. With
the discrete topology on each source, they are formally smooth for the adic topology defined by
the maximal ideal of the corresponding target. -/
@[stacks 07QN]
theorem henselization_formallyEtale_and_isFormallySmooth
    (R Rh Rsh : Type u)
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh] [Algebra Rh Rsh]
    [IsScalarTower R Rh Rsh]
    (κsep : Type v)
    [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh]
    [IsHenselization R κsep Rsh]
    [IsLocalHom (algebraMap Rh Rsh)] :
    Algebra.FormallyEtale R Rh ∧
      Algebra.FormallyEtale Rh Rsh ∧
      Algebra.FormallyEtale R Rsh ∧
      (letI : TopologicalSpace R := ⊥
       letI : DiscreteTopology R := ⟨rfl⟩
       letI := (maximalIdeal Rh).adicTopology
       letI : IsTopologicalRing Rh := (maximalIdeal Rh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rh Rh := (maximalIdeal Rh).isLinearTopology
       IsFormallySmooth (algebraMap R Rh)) ∧
      (letI : TopologicalSpace Rh := ⊥
       letI : DiscreteTopology Rh := ⟨rfl⟩
       letI := (maximalIdeal Rsh).adicTopology
       letI : IsTopologicalRing Rsh := (maximalIdeal Rsh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rsh Rsh := (maximalIdeal Rsh).isLinearTopology
       IsFormallySmooth (algebraMap Rh Rsh)) ∧
      (letI : TopologicalSpace R := ⊥
       letI : DiscreteTopology R := ⟨rfl⟩
       letI := (maximalIdeal Rsh).adicTopology
       letI : IsTopologicalRing Rsh := (maximalIdeal Rsh).ringFilterBasis.isTopologicalRing
       letI : IsLinearTopology Rsh Rsh := (maximalIdeal Rsh).isLinearTopology
       IsFormallySmooth (algebraMap R Rsh)) := by
  have hRh : Algebra.FormallyEtale R Rh :=
    formallyEtale_of_ind_etale R Rh
      (IsHenselization.ind_etale_of_universe_le (R := R) (L := ResidueField R))
  have hRsh : Algebra.FormallyEtale R Rsh :=
    formallyEtale_of_ind_etale R Rsh (IsHenselization.ind_etale_of_universe_le (R := R) (L := κsep))
  have hmid : Algebra.FormallyEtale Rh Rsh :=
    Algebra.FormallyEtale.of_restrictScalars (R := R) (A := Rh) (B := Rsh)
  exact ⟨hRh, hmid, hRsh, isFormallySmooth_adic_of_formallyEtale R Rh hRh,
    isFormallySmooth_adic_of_formallyEtale Rh Rsh hmid,
    isFormallySmooth_adic_of_formallyEtale R Rsh hRsh⟩

end

end

end

end
