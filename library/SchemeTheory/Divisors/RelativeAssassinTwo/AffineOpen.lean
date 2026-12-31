/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RelativeAssassinTwo/AffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.RelativeAssassin
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Ideal.RelativeAssassin.Defs
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The relative assassin on an affine open

For a morphism of schemes and a quasi-coherent module, a prime in the relative assassin of the
module of sections over an affine open determines a point of the relative assassin of the sheaf. The
converse holds when the fibres are locally Noetherian.

## Main definitions

* `AlgebraicGeometry.specPullbackSectionsIso`: global sections of the pullback of a quasi-coherent
  module along a morphism of affine schemes are the extension of scalars of its global sections

## Main results

* `AlgebraicGeometry.mem_relativeAssassin_of_mem_relativeAssassin_sections`: a relative associated
  prime of the sections on an affine open gives a relative associated point of the sheaf
* `AlgebraicGeometry.mem_relativeAssassin_sections_iff_of_locallyNoetherian_fibers`: with locally
  Noetherian fibres, the relative associated primes of affine sections are exactly the relative
  associated points of the sheaf

## References

* [Stacks Project, Tag 0CU5](https://stacks.math.columbia.edu/tag/0CU5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite TopologicalSpace

universe u v w

namespace AlgebraicGeometry

/-- A prime of `S` over the prime `p` of `R` is the inverse image of a prime of the fibre ring
`S ⊗[R] κ(p)`. -/
private lemma exists_comap_fiber_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (q : PrimeSpectrum S) :
    ∃ Q : PrimeSpectrum (S ⊗[R]
        (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField),
      PrimeSpectrum.comap (algebraMap S
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let e := PrimeSpectrum.preimageEquivFiber R S p
  refine ⟨PrimeSpectrum.comap
    (Algebra.TensorProduct.comm R S p.asIdeal.ResidueField).toRingHom (e ⟨q, rfl⟩), ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply ⟨q, rfl⟩)

/-- The base change of a module along `S ⟶ S ⊗[R] κ(p)`, computed as a tensor product over the
base ring. -/
private noncomputable def fiberModuleEquiv
    {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    (p : PrimeSpectrum R) :
    (S ⊗[R] p.asIdeal.ResidueField) ⊗[S] N ≃ₗ[S] N ⊗[R] p.asIdeal.ResidueField :=
  (TensorProduct.comm S _ N).trans
    (AlgebraTensorModule.cancelBaseChange R S S N p.asIdeal.ResidueField)

private lemma isUnit_algebraMap_tensor_residueField {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) {r : R} (hr : r ∉ p.asIdeal) :
    IsUnit (algebraMap R (S ⊗[R] p.asIdeal.ResidueField) r) := by
  let : Algebra p.asIdeal.ResidueField (S ⊗[R] p.asIdeal.ResidueField) :=
    Algebra.TensorProduct.rightAlgebra
  have hr0 : algebraMap R p.asIdeal.ResidueField r ≠ 0 := by
    intro hr0
    apply hr
    have : r ∈ RingHom.ker (algebraMap R p.asIdeal.ResidueField) :=
      RingHom.mem_ker.mpr hr0
    rwa [Ideal.ker_algebraMap_residueField] at this
  rw [IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField (S ⊗[R] p.asIdeal.ResidueField)]
  exact (isUnit_iff_ne_zero.mpr hr0).map
    (algebraMap p.asIdeal.ResidueField (S ⊗[R] p.asIdeal.ResidueField))

private lemma exists_algebraMap_mul_eq_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) (c : S ⊗[R] p.asIdeal.ResidueField) :
    ∃ r ∉ p.asIdeal, ∃ s : S, algebraMap R (S ⊗[R] p.asIdeal.ResidueField) r * c =
      algebraMap S (S ⊗[R] p.asIdeal.ResidueField) s := by
  let comm := Algebra.TensorProduct.comm R S p.asIdeal.ResidueField
  obtain ⟨r, hr, s, hrs⟩ := Ideal.Fiber.exists_smul_eq_one_tmul (p := p.asIdeal) (comm c)
  refine ⟨r, hr, s, ?_⟩
  have h := congrArg comm.symm hrs
  have h₁ : comm.symm (r • comm c) = algebraMap R (S ⊗[R] p.asIdeal.ResidueField) r * c := by
    calc
      comm.symm (r • comm c) = r • comm.symm (comm c) :=
        comm.symm.toLinearEquiv.map_smul r (comm c)
      _ = r • c := by rw [comm.symm_apply_apply]
      _ = algebraMap R _ r * c := Algebra.smul_def _ _
  have h₂ : comm.symm (1 ⊗ₜ[R] s) = algebraMap S (S ⊗[R] p.asIdeal.ResidueField) s := by
    exact Algebra.TensorProduct.comm_symm_tmul _ _ _
  rwa [h₁, h₂] at h

/-- An ideal of a fibre ring `S ⊗[R] κ(p)` is the annihilator of an element once the two have the
same elements coming from `S`. -/
private lemma colon_singleton_eq_of_forall_algebraMap {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : PrimeSpectrum R) [AddCommGroup M] [Module (S ⊗[R] p.asIdeal.ResidueField) M]
    (z : M) (Q : Ideal (S ⊗[R] p.asIdeal.ResidueField))
    (h : ∀ s : S, algebraMap S (S ⊗[R] p.asIdeal.ResidueField) s • z = 0 ↔
      algebraMap S (S ⊗[R] p.asIdeal.ResidueField) s ∈ Q) :
    (⊥ : Submodule (S ⊗[R] p.asIdeal.ResidueField) M).colon {z} = Q := by
  ext c
  obtain ⟨r, hr, s, hrs⟩ := exists_algebraMap_mul_eq_algebraMap p c
  have hunit := isUnit_algebraMap_tensor_residueField (S := S) p hr
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← hunit.smul_eq_zero, smul_smul, hrs, h,
    ← hrs, Ideal.unit_mul_mem_iff_mem Q hunit]

private lemma relativeAssassin_fiber_exact_annihilator
    {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {q : PrimeSpectrum S} (h : q ∈ Module.relativeAssassin R S N)
    (Q : PrimeSpectrum (S ⊗[R]
      (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField))
    (hcomap : PrimeSpectrum.comap (algebraMap S
      (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q) :
    IsStrictlyAssociatedPrime
      (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
      ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N)
      Q.asIdeal := by
  rcases (Module.mem_relativeAssassin_iff (R := R) (S := S) (N := N)).mp h with ⟨m, hm⟩
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let C := S ⊗[R] p.asIdeal.ResidueField
  let : IsScalarTower S C (C ⊗[S] N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => by simp)
  let e : C ⊗[S] N ≃ₗ[S] N ⊗[R] p.asIdeal.ResidueField :=
    fiberModuleEquiv (R := R) (S := S) (N := N) p
  refine ⟨Q.2, e.symm m, Submodule.colon_span.trans
    (colon_singleton_eq_of_forall_algebraMap p _ Q.asIdeal fun s => ?_)⟩
  have hs : s ∈ q.asIdeal ↔ s • m = 0 := by
    rw [← hm, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hQ : algebraMap S C s ∈ Q.asIdeal ↔ s ∈ q.asIdeal :=
    iff_of_eq (congrArg (fun q' : PrimeSpectrum S => s ∈ q'.asIdeal) hcomap)
  rw [algebraMap_smul, ← e.symm.map_smul, LinearEquiv.map_eq_zero_iff]
  exact hs.symm.trans hQ.symm

private lemma relativeAssassin_exists_fiber_associatedPrimeStacks
    {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {q : PrimeSpectrum S} (h : q ∈ Module.relativeAssassin R S N) :
    ∃ Q : PrimeSpectrum (S ⊗[R]
        (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField),
      IsStrictlyAssociatedPrime
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
        ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N)
        Q.asIdeal ∧
      PrimeSpectrum.comap (algebraMap S
        (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q := by
  obtain ⟨Q, hcomap⟩ := exists_comap_fiber_eq (R := R) q
  exact ⟨Q, relativeAssassin_fiber_exact_annihilator h Q hcomap, hcomap⟩

private lemma relativeAssassin_of_fiber_associatedPrimeStacks
    {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    {q : PrimeSpectrum S}
    (Q : PrimeSpectrum (S ⊗[R]
      (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField))
    (hQ : IsStrictlyAssociatedPrime
      (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)
      ((S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) ⊗[S] N)
      Q.asIdeal)
    (hcomap : PrimeSpectrum.comap (algebraMap S
      (S ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)) Q = q) :
    q ∈ Module.relativeAssassin R S N := by
  rcases hQ with ⟨_, z, hz⟩
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let C := S ⊗[R] p.asIdeal.ResidueField
  let : IsScalarTower S C (C ⊗[S] N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => by simp)
  have hcolonC : (⊥ : Submodule C (C ⊗[S] N)).colon {z} = Q.asIdeal :=
    Submodule.colon_span.symm.trans hz
  let e : C ⊗[S] N ≃ₗ[S] N ⊗[R] p.asIdeal.ResidueField :=
    fiberModuleEquiv (R := R) (S := S) (N := N) p
  have hecolon : (⊥ : Submodule S (N ⊗[R] p.asIdeal.ResidueField)).colon {e z} =
      (⊥ : Submodule S (C ⊗[S] N)).colon {z} := by
    ext r
    simp only [Submodule.mem_colon_singleton]
    change r • e z = 0 ↔ r • z = 0
    rw [← e.map_smul, LinearEquiv.map_eq_zero_iff]
  refine (Module.mem_relativeAssassin_iff (R := R) (S := S) (N := N)).mpr ⟨e z, ?_⟩
  calc
    (⊥ : Submodule S (N ⊗[R] p.asIdeal.ResidueField)).colon {e z} =
        (⊥ : Submodule S (C ⊗[S] N)).colon {z} := hecolon
    _ = (Q.asIdeal).comap (algebraMap S C) := by
      ext r
      simp only [Ideal.mem_comap, ← hcolonC, Submodule.mem_colon_singleton,
        Submodule.mem_bot]
      rw [algebraMap_smul C r z]
    _ = q.asIdeal := congrArg PrimeSpectrum.asIdeal hcomap

private lemma isAssociatedPrimeStacks_iff_comap
    {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (e : S ≃+* R) (l : M ≃+ N)
    (hl : ∀ (s : S) (m : M), l (e s • m) = s • l m) (p : Ideal R) :
    IsStrictlyAssociatedPrime R M p ↔
      IsStrictlyAssociatedPrime S N (p.comap e.toRingHom) := by
  constructor
  · rintro ⟨hp, m, hm⟩
    refine ⟨Ideal.comap_isPrime _ _, l m, ?_⟩
    ext s
    rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot, Ideal.mem_comap, ← hm,
      Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← hl, map_eq_zero_iff _ l.injective,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  · rintro ⟨hp, n, hn⟩
    have hp' : p.IsPrime := by
      have h := Ideal.comap_isPrime e.symm.toRingHom (p.comap e.toRingHom)
      have he : (p.comap e.toRingHom).comap e.symm.toRingHom = p := by
        ext r
        change e (e.symm r) ∈ p ↔ r ∈ p
        rw [e.apply_symm_apply]
      rwa [he] at h
    refine ⟨hp', l.symm n, ?_⟩
    ext r
    obtain ⟨s, rfl⟩ := e.surjective r
    rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot]
    have h := SetLike.ext_iff.mp hn s
    simp only [Submodule.mem_colon_span_singleton, Submodule.mem_bot, Ideal.mem_comap] at h
    change s • n = 0 ↔ e s ∈ p at h
    rw [← h, ← l.apply_symm_apply n, ← hl, map_eq_zero_iff _ l.injective]
    simp

private lemma primeIdealOf_spec_top (R : CommRingCat.{u}) (p : Spec R) :
    (isAffineOpen_top (Spec R)).primeIdealOf ⟨p, trivial⟩ =
      p.comap (Scheme.ΓSpecIso R).hom.hom := by
  apply (isAffineOpen_top (Spec R)).fromSpec.isOpenEmbedding.injective
  rw [IsAffineOpen.fromSpec_primeIdealOf, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv]
  change p = (Spec.map (Scheme.ΓSpecIso R).hom ≫
    Spec.map (Scheme.ΓSpecIso R).inv) p
  simp

private lemma isAssociatedPrimeStacks_restrict_iff
    {X : Scheme.{u}} {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (F : X.Modules) (p : Spec R) :
    IsStrictlyAssociatedPrime R Γ(F.restrict g, ⊤) p.asIdeal ↔
      IsStrictlyAssociatedPrime Γ(X, g ''ᵁ ⊤) Γ(F, g ''ᵁ ⊤)
        (((isAffineOpen_top (Spec R)).image_of_isOpenImmersion g).primeIdealOf
          ⟨g p, by exact ⟨p, trivial, rfl⟩⟩).asIdeal := by
  let W := g ''ᵁ (⊤ : (Spec R).Opens)
  let e : Γ(X, W) ≅ R := (g.appIso ⊤) ≪≫ Scheme.ΓSpecIso R
  let l : Γ(F.restrict g, ⊤) ≃+ Γ(F, W) :=
    { toFun := (F.restrictAppIso g ⊤).hom
      invFun := (F.restrictAppIso g ⊤).inv
      left_inv m := ConcreteCategory.congr_hom (F.restrictAppIso g ⊤).hom_inv_id m
      right_inv m := ConcreteCategory.congr_hom (F.restrictAppIso g ⊤).inv_hom_id m
      map_add' := map_add _ }
  have hl (s : Γ(X, W)) (m : Γ(F.restrict g, ⊤)) :
      l (e.hom s • m) = s • l m := by
    rw [Scheme.Modules.smul_Spec_def]
    simp only [Opens.leTop, homOfLE_refl, op_id]
    change (F.restrictAppIso g ⊤).hom
      ((Scheme.ΓSpecIso R).inv (e.hom s) • m) = _
    rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
    simp only [e, Iso.trans_hom, ← CommRingCat.comp_apply, Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
    rfl
  have hprime := IsAffineOpen.comap_primeIdealOf_appLE (f := g)
    W ((isAffineOpen_top (Spec R)).image_of_isOpenImmersion g)
    ⊤ (isAffineOpen_top (Spec R)) (by simp [W]) (x := p) trivial
  rw [primeIdealOf_spec_top, show g.appLE W ⊤ (by simp [W]) = (g.appIso ⊤).hom by
    rw [Scheme.Hom.appIso_hom']] at hprime
  exact (isAssociatedPrimeStacks_iff_comap e.commRingCatIsoToRingEquiv l hl p.asIdeal).trans
    (iff_of_eq (congrArg (fun q => IsStrictlyAssociatedPrime Γ(X, W) Γ(F, W) q.asIdeal) hprime))

/-- Global sections of the pullback of a quasi-coherent module along a morphism of affine
schemes are the extension of scalars of its global sections. -/
public noncomputable def specPullbackSectionsIso
    (A B : CommRingCat.{u}) (g : A ⟶ B) (G : (Spec A).Modules)
    [G.IsQuasicoherent] :
    (moduleSpecΓFunctor (R := B)).obj ((Scheme.Modules.pullback (Spec.map g)).obj G) ≅
      (ModuleCat.extendScalars g.hom).obj ((moduleSpecΓFunctor (R := A)).obj G) := by
  let M := (modulesSpecToSheaf.obj G).presheaf.obj (Opposite.op ⊤)
  have hG : IsIso G.fromTildeΓ := inferInstance
  let eG : (tilde.functor (R := A)).obj M ≅ G :=
    @CategoryTheory.asIso _ _ _ _ G.fromTildeΓ hG
  let e : (Scheme.Modules.pullback (Spec.map g)).obj G ≅
      (tilde.functor (R := B)).obj ((ModuleCat.extendScalars g.hom).obj M) :=
    (Scheme.Modules.pullback (Spec.map g)).mapIso eG.symm ≪≫
      (pullbackTildeIso A B g).app M
  exact (moduleSpecΓFunctor (R := B)).mapIso e ≪≫
    (tilde.toTildeΓNatIso (R := B)).symm.app ((ModuleCat.extendScalars g.hom).obj M)

/-- The global sections of the restriction of a pullback to an affine chart of the source are the
base change of the sections over an affine open of the target. -/
private noncomputable def chartPullbackSectionsIso
    {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) (B : CommRingCat.{u})
    (a : Γ(X, U) ⟶ B) (j : Spec B ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ g = Spec.map a ≫ hU.fromSpec) :
    moduleSpecΓFunctor.obj (((Scheme.Modules.pullback g).obj F).restrict j) ≅
      (ModuleCat.extendScalars a.hom).obj (ModuleCat.of Γ(X, U) Γ(F, U)) := by
  let G := F.restrict hU.fromSpec
  let e : ((Scheme.Modules.pullback g).obj F).restrict j ≅
      (Scheme.Modules.pullback (Spec.map a)).obj G :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫
    (Scheme.Modules.pullbackComp j g).app F ≪≫
    (Scheme.Modules.pullbackCongr hj).app F ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map a) hU.fromSpec).app F).symm ≪≫
    (Scheme.Modules.pullback (Spec.map a)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F).symm
  exact moduleSpecΓFunctor.mapIso e ≪≫
    specPullbackSectionsIso Γ(X, U) B a G ≪≫
    (ModuleCat.extendScalars a.hom).mapIso (affineSectionsLinearEquiv F hU).toModuleIso

private lemma SpecMap_algebraMap_residueField_comp_fromSpec {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (p : PrimeSpectrum Γ(S, V)) :
    letI pt : Spec Γ(S, V) := p
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) p.asIdeal.ResidueField)) ≫ hV.fromSpec =
      Spec.map (asIso (hV.fromSpec.residueFieldMap pt) ≪≫
        Scheme.Spec.residueFieldIso Γ(S, V) pt).hom ≫ S.fromSpecResidueField (hV.fromSpec pt) := by
  let pt : Spec Γ(S, V) := p
  have h : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) p.asIdeal.ResidueField)) =
      Spec.map (Scheme.Spec.residueFieldIso Γ(S, V) pt).hom ≫
        (Spec Γ(S, V)).fromSpecResidueField pt := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp_assoc,
      Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  exact ((congrArg (· ≫ hV.fromSpec) h).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) (hV.fromSpec.SpecMap_residueFieldMap_fromSpecResidueField pt).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Spec.map_comp _ _).symm)))

/-- The image in `X` of a map of fibre products `X' ×_{S'} Y' ⟶ X ×_S Y` with `Y' ⟶ Y`
surjective. -/
private lemma range_comp_pullbackMap_comp_fst {W X' Y' S' X Y S : Scheme.{u}} {f' : X' ⟶ S'}
    {g' : Y' ⟶ S'} {f : X ⟶ S} {g : Y ⟶ S} (k : W ⟶ pullback f' g') [Surjective k]
    (i₁ : X' ⟶ X) (i₂ : Y' ⟶ Y) [Surjective i₂] (i₃ : S' ⟶ S) [Mono i₃]
    (e₁ : f' ≫ i₃ = i₁ ≫ f) (e₂ : g' ≫ i₃ = i₂ ≫ g) :
    Set.range ((k ≫ pullback.map f' g' f g i₁ i₂ i₃ e₁ e₂) ≫ pullback.fst f g) =
      Set.range i₁ ∩ Set.range (pullback.fst f g) := by
  have hcomp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
      Set.range (a ≫ b) = b '' Set.range a := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => Scheme.Hom.comp_apply a b x)
  rw [hcomp, hcomp, k.surjective.range_eq, Set.image_univ, Scheme.Pullback.range_map,
    i₂.surjective.range_eq, Set.preimage_univ, Set.inter_univ, Set.image_preimage_eq_inter_range]

private lemma exists_fiberChart {X S : Scheme.{u}} (f : X ⟶ S)
    (U : X.Opens) (V : S.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) (q : PrimeSpectrum Γ(X, U)) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    let p := PrimeSpectrum.comap (algebraMap Γ(S, V) Γ(X, U)) q
    let C := Γ(X, U) ⊗[Γ(S, V)] p.asIdeal.ResidueField
    ∃ (s : S) (j : Spec (.of C) ⟶ f.fiber s),
      s = f (hU.fromSpec q) ∧ IsOpenImmersion j ∧
      j ≫ f.fiberι s = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) ≫ hU.fromSpec ∧
      Set.range (j ≫ f.fiberι s) = Set.range hU.fromSpec ∩ f ⁻¹' {s} := by
  let R := Γ(S, V)
  let A := Γ(X, U)
  let : Algebra R A := (f.appLE V U hUV).hom.toAlgebra
  let p := PrimeSpectrum.comap (algebraMap R A) q
  let pt : Spec R := p
  let K := p.asIdeal.ResidueField
  let s := hV.fromSpec pt
  let e : S.residueField s ≅ CommRingCat.of K :=
    asIso (hV.fromSpec.residueFieldMap pt) ≪≫ Scheme.Spec.residueFieldIso R pt
  let b : Spec (.of K) ⟶ Spec (S.residueField s) := Spec.map e.hom
  have hb : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ hV.fromSpec =
      b ≫ S.fromSpecResidueField s :=
    SpecMap_algebraMap_residueField_comp_fromSpec hV p
  have ha : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ hV.fromSpec = hU.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
  have : IsIso b := inferInstanceAs (IsIso (Scheme.Spec.mapIso e.op).hom)
  let m := pullback.map
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) f (S.fromSpecResidueField s)
    hU.fromSpec b hV.fromSpec ha hb
  let j := (pullbackSpecIso R A K).inv ≫ m
  have : IsOpenImmersion m := inferInstance
  have hjopen : IsOpenImmersion j := inferInstance
  have hj : j ≫ f.fiberι s =
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] K))) ≫ hU.fromSpec := by
    dsimp only [j, m, Scheme.Hom.fiberι, pullback.map]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst']
  exact ⟨s, j, congrArg (fun k : Spec A ⟶ S => k q) ha, hjopen, hj,
    (range_comp_pullbackMap_comp_fst _ _ _ _ _ _).trans (congrArg _ (f.range_fiberι s))⟩

/-- Extension of scalars along the structure map of an algebra is the tensor product with the
algebra. -/
private noncomputable def extendScalarsAlgebraMapIso
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : ModuleCat.{w} R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≅ ModuleCat.of S (S ⊗[R] M) := by
  let S' := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let : IsScalarTower R S S' := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : S' ≃ₗ[S] S := LinearEquiv.refl S S
  exact (AlgebraTensorModule.congr e (LinearEquiv.refl R M)).toModuleIso

private lemma isAssociatedPrimeStacks_iff_of_linearEquiv
    {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) (p : Ideal R) :
    IsStrictlyAssociatedPrime R M p ↔ IsStrictlyAssociatedPrime R N p := by
  have h : p.comap (RingEquiv.refl R).toRingHom = p := by ext; rfl
  simpa only [h] using
    isAssociatedPrimeStacks_iff_comap (RingEquiv.refl R) e.toAddEquiv e.map_smul p

private lemma isAssociatedPoint_of_isAssociatedPrimeStacks_restrict
    {X : Scheme.{u}} {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (F : X.Modules) [F.IsQuasicoherent] (p : Spec R)
    (h : IsStrictlyAssociatedPrime R Γ(F.restrict g, ⊤) p.asIdeal) :
    DCAG.Divisors.IsAssociatedPoint F (g p) :=
  isAssociatedPoint_of_isAssociatedPrime_sections F (g ''ᵁ ⊤)
    ((isAffineOpen_top (Spec R)).image_of_isOpenImmersion g) ⟨p, trivial, rfl⟩
    ((isAssociatedPrimeStacks_restrict_iff g F p).mp h)

private lemma isAssociatedPrimeStacks_restrict_of_isAssociatedPoint
    {X : Scheme.{u}} [IsLocallyNoetherian X] {R : CommRingCat.{u}}
    (g : Spec R ⟶ X) [IsOpenImmersion g]
    (F : X.Modules) [F.IsQuasicoherent] (p : Spec R)
    (h : DCAG.Divisors.IsAssociatedPoint F (g p)) :
    IsStrictlyAssociatedPrime R Γ(F.restrict g, ⊤) p.asIdeal :=
  (isAssociatedPrimeStacks_restrict_iff g F p).mpr
    ((isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian
      F (g ''ᵁ ⊤) ((isAffineOpen_top (Spec R)).image_of_isOpenImmersion g)
      ⟨p, trivial, rfl⟩).mpr h)

/-- Associated primes of the sections of the restriction of a pullback to an affine chart are
those of the base change of the sections over an affine open. -/
private lemma isAssociatedPrimeStacks_chart_iff
    {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) (C : CommRingCat.{u}) [Algebra Γ(X, U) C]
    (j : Spec C ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) ≫ hU.fromSpec)
    (Q : Ideal C) :
    IsStrictlyAssociatedPrime C Γ(((Scheme.Modules.pullback g).obj F).restrict j, ⊤) Q ↔
      IsStrictlyAssociatedPrime C (C ⊗[Γ(X, U)] Γ(F, U)) Q :=
  isAssociatedPrimeStacks_iff_of_linearEquiv
    (chartPullbackSectionsIso g F U hU C (CommRingCat.ofHom (algebraMap Γ(X, U) C)) j hj ≪≫
    extendScalarsAlgebraMapIso (S := C) (ModuleCat.of Γ(X, U) Γ(F, U))).toLinearEquiv Q

/-- A point of a chart of the fibre maps to the point of `X` given by the contraction. -/
private lemma apply_eq_fromSpec_comap
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) (hU : IsAffineOpen U) (C : CommRingCat.{u})
    [Algebra Γ(X, U) C] (j : Spec C ⟶ Y)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) ≫ hU.fromSpec)
    (Q : PrimeSpectrum C) :
    g (j Q) = hU.fromSpec (PrimeSpectrum.comap (algebraMap Γ(X, U) C) Q) :=
  congrArg (fun k : Spec (CommRingCat.of C) ⟶ X => k Q) hj

/-- A point of `Y` over a point of `U` in the image of the chart is the image of a point of the
chart which contracts to the prime of that point. -/
private lemma exists_apply_eq_and_comap_eq
    {X Y : Scheme.{u}} (g : Y ⟶ X) (hg : Function.Injective g) (U : X.Opens) (hU : IsAffineOpen U)
    (C : CommRingCat.{u}) [Algebra Γ(X, U) C] (j : Spec C ⟶ Y)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) ≫ hU.fromSpec)
    (z : Y) (hz : g z ∈ U) (hmem : g z ∈ Set.range (j ≫ g)) :
    ∃ Q : PrimeSpectrum C, j Q = z ∧
      PrimeSpectrum.comap (algebraMap Γ(X, U) C) Q = hU.primeIdealOf ⟨g z, hz⟩ := by
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hg hQ, hU.fromSpec.isOpenEmbedding.injective
    ((apply_eq_fromSpec_comap g U hU C j hj Q).symm.trans
      (hQ.trans (hU.fromSpec_primeIdealOf ⟨g z, hz⟩).symm))⟩

/-- A relative associated prime of the sections on an affine open gives a relative associated point
of the sheaf ([Stacks, Tag 0CU5]). -/
@[stacks 0CU5 "forward implication"]
public theorem mem_relativeAssassin_of_mem_relativeAssassin_sections
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (V : S.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) {x : X} (hx : x ∈ U) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(S, V) Γ(F, U) :=
      Module.compHom Γ(F, U) (f.appLE V U hUV).hom
    letI : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
      IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(F, U)
    (hU.primeIdealOf ⟨x, hx⟩) ∈
      Module.relativeAssassin Γ(S, V) Γ(X, U) Γ(F, U) →
      x ∈ DCAG.Divisors.relativeAssassin f F := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Module Γ(S, V) Γ(F, U) := Module.compHom Γ(F, U) (f.appLE V U hUV).hom
  let : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
    IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(F, U)
  intro h
  let q := hU.primeIdealOf ⟨x, hx⟩
  let p := PrimeSpectrum.comap (algebraMap Γ(S, V) Γ(X, U)) q
  let C := Γ(X, U) ⊗[Γ(S, V)] p.asIdeal.ResidueField
  obtain ⟨Q, hQ, hcomap⟩ := relativeAssassin_exists_fiber_associatedPrimeStacks h
  obtain ⟨s, j, -, hjopen, hj, -⟩ := exists_fiberChart f U V hU hV hUV q
  change Spec (CommRingCat.of C) ⟶ f.fiber s at j
  let := hjopen
  let G := (Scheme.Modules.pullback (f.fiberι s)).obj F
  have : G.IsQuasicoherent := DCAG.Modules.isQuasicoherent_pullback (f.fiberι s) F inferInstance
  have hQ' := (isAssociatedPrimeStacks_chart_iff (f.fiberι s) F U hU (.of C) j hj Q.asIdeal).mpr hQ
  refine (DCAG.Divisors.mem_relativeAssassin f F x).mpr
    ⟨s, j Q, isAssociatedPoint_of_isAssociatedPrimeStacks_restrict j G Q hQ', ?_⟩
  have hproj := apply_eq_fromSpec_comap (f.fiberι s) U hU (.of C) j hj Q
  rw [hcomap] at hproj
  exact hproj.trans (hU.fromSpec_primeIdealOf ⟨x, hx⟩)

/-- With locally Noetherian fibres, the relative associated primes of affine sections are exactly
the relative associated points of the sheaf ([Stacks, Tag 0CU5]). -/
@[stacks 0CU5 "locally Noetherian equivalence"]
public theorem mem_relativeAssassin_sections_iff_of_locallyNoetherian_fibers
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (V : S.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) (hf : ∀ s : S, IsLocallyNoetherian (f.fiber s))
    {x : X} (hx : x ∈ U) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
    letI : Module Γ(S, V) Γ(F, U) :=
      Module.compHom Γ(F, U) (f.appLE V U hUV).hom
    letI : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
      IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(F, U)
    (hU.primeIdealOf ⟨x, hx⟩) ∈
      Module.relativeAssassin Γ(S, V) Γ(X, U) Γ(F, U) ↔
      x ∈ DCAG.Divisors.relativeAssassin f F := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Module Γ(S, V) Γ(F, U) := Module.compHom Γ(F, U) (f.appLE V U hUV).hom
  let : IsScalarTower Γ(S, V) Γ(X, U) Γ(F, U) :=
    IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(F, U)
  refine ⟨mem_relativeAssassin_of_mem_relativeAssassin_sections f F U V hU hV hUV hx, fun h => ?_⟩
  let q := hU.primeIdealOf ⟨x, hx⟩
  let p := PrimeSpectrum.comap (algebraMap Γ(S, V) Γ(X, U)) q
  let C := Γ(X, U) ⊗[Γ(S, V)] p.asIdeal.ResidueField
  obtain ⟨s, j, hs, hjopen, hj, hrange⟩ := exists_fiberChart f U V hU hV hUV q
  change Spec (CommRingCat.of C) ⟶ f.fiber s at j
  obtain ⟨t, z, hz, rfl⟩ := (DCAG.Divisors.mem_relativeAssassin f F x).mp h
  have hzt : f (f.fiberι t z) = t := (f.range_fiberι t).le ⟨z, rfl⟩
  have hst : s = t := hs.trans ((congrArg f (hU.fromSpec_primeIdealOf ⟨_, hx⟩)).trans hzt)
  cases hst
  have := hjopen
  obtain ⟨Q, hQ, hcomap⟩ := exists_apply_eq_and_comap_eq (f.fiberι s)
    (f.fiberι s).isEmbedding.injective U hU (.of C) j hj z hx
    (hrange.ge ⟨⟨q, hU.fromSpec_primeIdealOf ⟨_, hx⟩⟩, hzt⟩)
  let G := (Scheme.Modules.pullback (f.fiberι s)).obj F
  have : G.IsQuasicoherent := DCAG.Modules.isQuasicoherent_pullback (f.fiberι s) F inferInstance
  have : IsLocallyNoetherian (f.fiber s) := hf s
  exact relativeAssassin_of_fiber_associatedPrimeStacks Q
    ((isAssociatedPrimeStacks_chart_iff (f.fiberι s) F U hU (.of C) j hj Q.asIdeal).mp
      (isAssociatedPrimeStacks_restrict_of_isAssociatedPoint j G Q (hQ.symm ▸ hz))) hcomap

end AlgebraicGeometry

end
