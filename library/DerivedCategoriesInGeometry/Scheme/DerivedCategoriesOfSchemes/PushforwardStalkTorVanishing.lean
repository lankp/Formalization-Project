/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/PushforwardStalkTorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackSingleTorVanishing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.SheavesOfModules.PresheafUnitStalk
public import Preliminaries.SheavesOfModules.PullbackTensorIso.StalkRingComparison
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk

/-!
# Tor independence and the stalks of a direct image

Let `f : X ⟶ S` and `g : S' ⟶ S` be Tor independent morphisms of schemes with `g` affine. Then
`Tor_n^{𝒪_{S,f(x)}}(𝒪_{X,x}, (g_*𝒪_{S'})_{f(x)}) = 0` for all `x ∈ X` and `n > 0`.

## Main results

* `AlgebraicGeometry.stalkTorVanishing_pushforwardStructureSheaf`: this statement.

## References

* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08IA](https://stacks.math.columbia.edu/tag/08IA)
* [Stacks Project, Tag 0FXV](https://stacks.math.columbia.edu/tag/0FXV)
* [Stacks Project, Tag 08HW](https://stacks.math.columbia.edu/tag/08HW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction
open AlgebraicGeometry.SheafOfModules
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### The ring-theoretic step -/

/-- A localization of rings is flat. -/
private theorem flat_of_isLocalization {T L : Type u} [CommRing T] [CommRing L] (φ : T →+* L)
    (M : Submonoid T) (h : @IsLocalization T _ M L _ φ.toAlgebra) : φ.Flat := by
  let := φ.toAlgebra
  have := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L M)
  rwa [RingHom.algebraMap_toAlgebra] at this

/-- Let `q` be a prime of the `R`-algebra `A` over `p ⊂ R`. Then `A_q` is flat over
`A ⊗_R R_p`. -/
private theorem flat_lift_of_le_primeCompl {R A Rp Aq : Type u} [CommRing R] [CommRing A]
    [CommRing Rp] [CommRing Aq] [Algebra R A] [Algebra R Rp] [Algebra A Aq] [Algebra R Aq]
    [Algebra Rp Aq] [IsScalarTower R A Aq] [IsScalarTower R Rp Aq] (p : Ideal R) [p.IsPrime]
    (q : Ideal A) [q.IsPrime] (hpq : q.comap (algebraMap R A) = p)
    [IsLocalization p.primeCompl Rp] [IsLocalization q.primeCompl Aq] :
    RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A Aq)
      (IsScalarTower.toAlgHom R Rp Aq) (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let ψ := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A Aq)
    (IsScalarTower.toAlgHom R Rp Aq) (fun _ _ ↦ Commute.all _ _)
  have hle : Algebra.algebraMapSubmonoid A p.primeCompl ≤ q.primeCompl := by
    rintro _ ⟨r, hr, rfl⟩ hmem
    exact hr (hpq ▸ hmem)
  let : Algebra (A ⊗[R] Rp) Aq := ψ.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[R] Rp) Aq := IsScalarTower.of_algebraMap_eq' (by
    ext a
    change (algebraMap A Aq) a = ψ (algebraMap A (A ⊗[R] Rp) a)
    simp [ψ, Algebra.TensorProduct.algebraMap_apply])
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[R] Rp) q.primeCompl) Aq :=
    IsLocalization.isLocalization_of_submonoid_le _ _
      (Algebra.algebraMapSubmonoid A p.primeCompl) _ hle
  exact flat_of_isLocalization _ (Algebra.algebraMapSubmonoid (A ⊗[R] Rp) q.primeCompl) this

/-- Let `B` be an `R`-algebra and `p` a prime of `R`. Then the localization `B_p` is flat over
`R_p ⊗_R B`. -/
private theorem flat_lift_of_algebraMapSubmonoid {R B Rp Bp : Type u} [CommRing R] [CommRing B]
    [CommRing Rp] [CommRing Bp] [Algebra R B] [Algebra R Rp] [Algebra B Bp] [Algebra R Bp]
    [Algebra Rp Bp] [IsScalarTower R B Bp] [IsScalarTower R Rp Bp] (p : Ideal R) [p.IsPrime]
    [IsLocalization p.primeCompl Rp]
    [IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) Bp] :
    RingHom.Flat (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R Rp Bp)
      (IsScalarTower.toAlgHom R B Bp) (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let : Algebra B (Rp ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let ψ := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R Rp Bp)
    (IsScalarTower.toAlgHom R B Bp) (fun _ _ ↦ Commute.all _ _)
  let : Algebra (Rp ⊗[R] B) Bp := ψ.toRingHom.toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) (Rp ⊗[R] B) :=
    IsLocalization.tensorRight (S := B) (A := Rp) p.primeCompl
  have : IsScalarTower B (Rp ⊗[R] B) Bp := IsScalarTower.of_algebraMap_eq' (by
    ext b
    change (algebraMap B Bp) b = ψ (algebraMap B (Rp ⊗[R] B) b)
    rw [Algebra.TensorProduct.right_algebraMap_apply]
    simp [ψ])
  have : IsLocalization (Algebra.algebraMapSubmonoid (Rp ⊗[R] B)
      (Algebra.algebraMapSubmonoid B p.primeCompl)) Bp :=
    IsLocalization.isLocalization_of_submonoid_le _ _
      (Algebra.algebraMapSubmonoid B p.primeCompl) _ le_rfl
  exact flat_of_isLocalization _ _ this

/-- Let `A` and `B` be Tor independent `R`-algebras and `q` a prime of `A` over `p ⊂ R`. Then `A_q`
and `B ⊗_R R_p` are Tor independent over `R_p`. -/
private theorem torIndependent_of_isLocalization
    {R A B Rp Aq Bp : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing Rp] [CommRing Aq] [CommRing Bp]
    [Algebra R A] [Algebra R B]
    [Algebra R Rp] [Algebra A Aq] [Algebra B Bp]
    [Algebra R Aq] [Algebra R Bp] [Algebra Rp Aq] [Algebra Rp Bp]
    [IsScalarTower R A Aq] [IsScalarTower R Rp Aq]
    [IsScalarTower R B Bp] [IsScalarTower R Rp Bp]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime]
    (hpq : q.comap (algebraMap R A) = p)
    [IsLocalization p.primeCompl Rp] [IsLocalization q.primeCompl Aq]
    [IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) Bp]
    (h : RingTheory.TorIndependence.TorIndependent R A B) :
    RingTheory.TorIndependence.TorIndependent Rp Aq Bp := by
  have hRflat : RingHom.Flat (algebraMap R Rp) :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Rp p.primeCompl)
  let fA : A →ₐ[R] Aq := IsScalarTower.toAlgHom R A Aq
  let fB : B →ₐ[R] Bp := IsScalarTower.toAlgHom R B Bp
  have hAflat := flat_lift_of_le_primeCompl (Rp := Rp) (Aq := Aq) p q hpq
  have hBflat := flat_lift_of_algebraMapSubmonoid (B := B) (Rp := Rp) (Bp := Bp) p
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
  intro i hi
  let e := _root_.TorChangeOfRings.extensionMap R Rp A B Aq Bp i fA fB
  have he : IsIso e :=
    _root_.TorChangeOfRings.isIso_extensionMap_of_flat
      R Rp A B Aq Bp fA fB hRflat hAflat hBflat i
  have : Subsingleton (_root_.TorChangeOfRings.torObj R i A B) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((RingTheory.TorIndependence.torIndependent_iff_isZero_tor R A B).mp h i hi)
  have hbig := (asIso e).isZero_iff.mp ((ModuleCat.extendScalars _).map_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr inferInstance))
  have : Subsingleton (_root_.TorChangeOfRings.torObj Rp i Aq Bp) :=
    (ModuleCat.isZero_iff_subsingleton.mp hbig :)
  exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

/-! ### The stalk of `g_*𝒪_{S'}` as a module over the stalk of `𝒪_S` -/

section Bridge

variable {S S' : Scheme.{u}} (g : S' ⟶ S) (s : S)

/-- The `𝒪_S`-module `g_*𝒪_{S'}`, over the structure sheaf of the ringed space `S`. -/
private abbrev pushforwardUnitMod : SheafOfModules.{u} (structureSheafRing S.toRingedSpace) :=
  (Scheme.Modules.pushforward g).obj (SheafOfModules.unit S'.ringCatSheaf)

/-- The map `𝒪_{S,s} ⟶ (g_*𝒪_{S'})_s` on stalks of sheaves of rings. -/
private abbrev pushforwardStalkRingMap :
    S.presheaf.stalk s ⟶
      TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} s).map g.c

/-- The stalk at `s` of `g_*𝒪_{S'}` as a sheaf of rings is its stalk as a sheaf of modules. -/
private def pushforwardStalkAddEquiv :
    (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s : Type u) ≃+
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (pushforwardUnitMod g).val.presheaf s) :=
  (SemilinearStalk.commStalkRingEquiv (g.base _* S'.presheaf) s).symm.toAddEquiv.trans
    (TopCat.Presheaf.unitStalkIso
      ((g.base _* S'.presheaf) ⋙ forget₂ CommRingCat.{u} RingCat.{u})
        s).addCommGroupIsoToAddEquiv

/-- The isomorphism `pushforwardStalkAddEquiv` sends the germ of a section to its germ. -/
private theorem pushforwardStalkAddEquiv_germ (V : S.Opens) (hs : s ∈ V) (b : Γ(S', g ⁻¹ᵁ V)) :
    pushforwardStalkAddEquiv g s (((g.base _* S'.presheaf).germ V s hs).hom b) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (pushforwardUnitMod g).val.presheaf V s hs).hom b := by
  have h1 : (SemilinearStalk.commStalkRingEquiv (g.base _* S'.presheaf) s).symm
      (((g.base _* S'.presheaf).germ V s hs).hom b) =
      (TopCat.Presheaf.germ (C := RingCat.{u})
        ((g.base _* S'.presheaf) ⋙ forget₂ CommRingCat.{u} RingCat.{u}) V s hs).hom b :=
    (RingEquiv.symm_apply_eq
        (SemilinearStalk.commStalkRingEquiv (g.base _* S'.presheaf) s)).mpr
      (SemilinearStalk.commStalkRingEquiv_germ (g.base _* S'.presheaf) s V hs b).symm
  exact (congrArg (AddCommGrpCat.Hom.hom (TopCat.Presheaf.unitStalkIso
      ((g.base _* S'.presheaf) ⋙ forget₂ CommRingCat.{u} RingCat.{u}) s).hom) h1).trans
    (TopCat.Presheaf.unitStalkIso_hom_germ
      ((g.base _* S'.presheaf) ⋙ forget₂ CommRingCat.{u} RingCat.{u}) s V hs b)

/-- The isomorphism `pushforwardStalkAddEquiv` is linear over the stalk of `𝒪_S`. -/
private theorem pushforwardStalkAddEquiv_smul
    (lam : ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing S.toRingedSpace).obj s))
    (t : (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s : Type u)) :
    pushforwardStalkAddEquiv g s
        ((pushforwardStalkRingMap g s).hom
          (SemilinearStalk.commStalkRingEquiv S.presheaf s lam) * t)
      = lam • pushforwardStalkAddEquiv g s t := by
  obtain ⟨V₁, hV₁, a₀, ha⟩ :=
    TopCat.Presheaf.exists_germ_eq (structureSheafRing S.toRingedSpace).obj lam
  obtain ⟨V₂, hV₂, b₀, hb⟩ := TopCat.Presheaf.exists_germ_eq (g.base _* S'.presheaf) t
  have hmem : s ∈ V₁ ⊓ V₂ := ⟨hV₁, hV₂⟩
  set V := V₁ ⊓ V₂
  let a : (structureSheafRing S.toRingedSpace).obj.obj (op V) :=
    ((structureSheafRing S.toRingedSpace).obj.map (homOfLE inf_le_left).op).hom a₀
  let b : Γ(S', g ⁻¹ᵁ V) :=
    ((g.base _* S'.presheaf).map (homOfLE (inf_le_right : V ≤ V₂)).op).hom b₀
  have ha' : (TopCat.Presheaf.germ (C := RingCat.{u})
      (structureSheafRing S.toRingedSpace).obj V s hmem).hom a = lam := by
    rwa [show a = ((structureSheafRing S.toRingedSpace).obj.map (homOfLE inf_le_left).op).hom a₀
      from rfl, TopCat.Presheaf.germ_res_apply]
  have hb' : ((g.base _* S'.presheaf).germ V s hmem).hom b = t := by
    rwa [show b = ((g.base _* S'.presheaf).map (homOfLE (inf_le_right : V ≤ V₂)).op).hom b₀
      from rfl, TopCat.Presheaf.germ_res_apply]
  rw [← ha', ← hb']
  have e1 : SemilinearStalk.commStalkRingEquiv S.presheaf s
      ((TopCat.Presheaf.germ (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj V s hmem).hom a) =
      (S.presheaf.germ V s hmem).hom a :=
    SemilinearStalk.commStalkRingEquiv_germ S.presheaf s V hmem a
  have e2 : (pushforwardStalkRingMap g s).hom
      ((S.presheaf.germ V s hmem).hom a) =
      ((g.base _* S'.presheaf).germ V s hmem).hom ((g.app V).hom a) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply V s hmem g.c a
  rw [e1, e2, ← map_mul, pushforwardStalkAddEquiv_germ g s V hmem,
    pushforwardStalkAddEquiv_germ g s V hmem]
  exact germ_hom_smul (structureSheafRing S.toRingedSpace) s
    (pushforwardUnitMod g).val V hmem a b

/-- The stalk of the sheaf of rings `g_*𝒪_{S'}`, as a module over the stalk of `𝒪_S`, is the stalk
of the sheaf of modules `g_*𝒪_{S'}`. -/
private def pushforwardStalkModuleIso :
    letI : Module (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj s))
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s : Type u) :=
      Module.compHom _ ((pushforwardStalkRingMap g s).hom.comp
        (SemilinearStalk.commStalkRingEquiv S.presheaf s).toRingHom)
    ModuleCat.of (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj s))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s : Type u) ≅
      (stalkFunctor (structureSheafRing S.toRingedSpace) s).obj (pushforwardUnitMod g) :=
  letI : Module (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing S.toRingedSpace).obj s))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) s : Type u) :=
    Module.compHom _ ((pushforwardStalkRingMap g s).hom.comp
      (SemilinearStalk.commStalkRingEquiv S.presheaf s).toRingHom)
  LinearEquiv.toModuleIso
    { pushforwardStalkAddEquiv g s with map_smul' := pushforwardStalkAddEquiv_smul g s }

end Bridge

/-- `torIndependent_of_isLocalization` for ring maps `φ : R → A`, `ψ : R → B`, localizations `r`,
`a`, `b` of `R`, `A`, `B`, and the induced maps `φ'`, `ψ'` between them. -/
private theorem torIndependent_of_isLocalization_ringHom
    {R A B Rp Aq Bp : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing Rp] [CommRing Aq] [CommRing Bp]
    (φ : R →+* A) (ψ : R →+* B) (r : R →+* Rp) (a : A →+* Aq) (b : B →+* Bp)
    (φ' : Rp →+* Aq) (ψ' : Rp →+* Bp) (hφ : φ'.comp r = a.comp φ) (hψ : ψ'.comp r = b.comp ψ)
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime] (hpq : q.comap φ = p)
    (hr : letI := r.toAlgebra; IsLocalization p.primeCompl Rp)
    (ha : letI := a.toAlgebra; IsLocalization q.primeCompl Aq)
    (hb : letI := b.toAlgebra; IsLocalization (p.primeCompl.map ψ) Bp)
    (h : letI := φ.toAlgebra; letI := ψ.toAlgebra
      RingTheory.TorIndependence.TorIndependent R A B) :
    letI := φ'.toAlgebra; letI := ψ'.toAlgebra
    RingTheory.TorIndependence.TorIndependent Rp Aq Bp := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := r.toAlgebra
  let := a.toAlgebra
  let := b.toAlgebra
  let := φ'.toAlgebra
  let := ψ'.toAlgebra
  let := (a.comp φ).toAlgebra
  let := (b.comp ψ).toAlgebra
  have : IsScalarTower R A Aq := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B Bp := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R Rp Aq := IsScalarTower.of_algebraMap_eq' hφ.symm
  have : IsScalarTower R Rp Bp := IsScalarTower.of_algebraMap_eq' hψ.symm
  have : IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) Bp := hb
  exact torIndependent_of_isLocalization p q hpq h

/-! ### Tag 08IA makes `g_*𝒪_{S'}` Tor-acyclic at the stalks -/

/-- The germ of a pulled back section is the image of its germ under the stalk map. -/
private theorem appLE_germ_eq {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (x : X) (hxV : x ∈ V) (a : Γ(Y, U)) :
    (X.presheaf.germ V x hxV) (f.appLE U V e a) =
      (f.stalkMap x) ((Y.presheaf.germ U (f x) (e hxV)) a) := by
  rw [show f.appLE U V e a = (X.presheaf.map (homOfLE e).op) ((f.app U) a) from rfl,
    X.presheaf.germ_res_apply (homOfLE e) x hxV]
  exact (Scheme.Hom.germ_stalkMap_apply f U x (e hxV) a).symm

/-- Let `V ⊂ S` and `U ⊂ f⁻¹V` be affine opens such that `𝒪_X(U)` and `𝒪_{S'}(g⁻¹V)` are Tor
independent over `𝒪_S(V)`. Then `𝒪_{X,x}` and `(g_*𝒪_{S'})_{f(x)}` are Tor independent over
`𝒪_{S,f(x)}` for all `x ∈ U`. -/
private theorem torIndependent_stalk {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom g] {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) (x : X) (hxU : x ∈ U)
    (hring : letI := (f.appLE V U hUV).hom.toAlgebra
      letI := (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom.toAlgebra
      RingTheory.TorIndependence.TorIndependent Γ(S, V) Γ(X, U) Γ(S', g ⁻¹ᵁ V)) :
    letI := (f.stalkMap x).hom.toAlgebra
    letI := (pushforwardStalkRingMap g (f.base x)).hom.toAlgebra
    RingTheory.TorIndependence.TorIndependent (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x)) := by
  have hsV : f.base x ∈ V := hUV hxU
  have happ : (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom = (g.app V).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app g)
  refine torIndependent_of_isLocalization_ringHom (f.appLE V U hUV).hom
    (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom (S.presheaf.germ V (f.base x) hsV).hom
    (X.presheaf.germ U x hxU).hom ((g.base _* S'.presheaf).germ V (f.base x) hsV).hom
    (f.stalkMap x).hom (pushforwardStalkRingMap g (f.base x)).hom
    (RingHom.ext fun a ↦ (appLE_germ_eq f hUV x hxU a).symm) (RingHom.ext fun a ↦ ?_)
    (hV.primeIdealOf ⟨f.base x, hsV⟩).asIdeal (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    congr($(IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU).1)
    (hV.isLocalization_stalk ⟨f.base x, hsV⟩) (hU.isLocalization_stalk ⟨x, hxU⟩) ?_ hring
  · rw [happ]
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply V (f.base x) hsV g.c a
  · rw [happ]
    exact hV.isLocalization_pushforwardStalk g hsV

/-- The map `𝒪_{S,f(x)} ⟶ 𝒪_{X,x}` on stalks of sheaves of commutative rings is the map on stalks of
sheaves of rings. -/
private theorem commStalkRingEquiv_symm_stalkMap {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (r : S.presheaf.stalk (f.base x)) :
    (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm ((f.stalkMap x).hom r) =
      (DCAG.RingedSpace.stalkRingMap f.toLRSHom.toShHom x).hom
        ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).symm r) := by
  refine ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm_apply_eq).mpr ?_
  have key := DFunLike.congr_fun (congrArg RingCat.Hom.hom
    (DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso f.toLRSHom.toShHom x))
    ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).symm r)
  change (SemilinearStalk.commStalkRingEquiv X.presheaf x)
      ((DCAG.RingedSpace.stalkRingMap f.toLRSHom.toShHom x).hom _) =
    (f.stalkMap x).hom ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x))
      ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).symm r)) at key
  rw [RingEquiv.apply_symm_apply] at key
  exact key.symm

/-- The Tor independence of `𝒪_{X,x}` and `(g_*𝒪_{S'})_{f(x)}` over `𝒪_{S,f(x)}`, for the stalks of
the structure sheaves as sheaves of rings that need not be commutative. -/
private theorem torIndependent_structureSheafRing_stalk {X S S' : Scheme.{u}} (f : X ⟶ S)
    (g : S' ⟶ S) (x : X)
    (hstalk : letI := (f.stalkMap x).hom.toAlgebra
      letI := (pushforwardStalkRingMap g (f.base x)).hom.toAlgebra
      RingTheory.TorIndependence.TorIndependent (S.presheaf.stalk (f.base x))
        (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x))) :
    letI := DCAG.RingedSpace.structureStalkCommRing S.toRingedSpace (f.base x)
    letI := DCAG.RingedSpace.structureStalkCommRing X.toRingedSpace x
    letI : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (structureSheafRing S.toRingedSpace).obj (f.base x)))
        (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (structureSheafRing X.toRingedSpace).obj x)) :=
      (DCAG.RingedSpace.stalkRingMap f.toLRSHom.toShHom x).hom.toAlgebra
    letI : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (structureSheafRing S.toRingedSpace).obj (f.base x)))
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x) :
          Type u) := ((pushforwardStalkRingMap g (f.base x)).hom.comp
      (SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).toRingHom).toAlgebra
    RingTheory.TorIndependence.TorIndependent
      (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj (f.base x)))
      (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X.toRingedSpace).obj x))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x)) := by
  let : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  let : Algebra (S.presheaf.stalk (f.base x))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x)) :=
    (pushforwardStalkRingMap g (f.base x)).hom.toAlgebra
  let := DCAG.RingedSpace.structureStalkCommRing S.toRingedSpace (f.base x)
  let := DCAG.RingedSpace.structureStalkCommRing X.toRingedSpace x
  let : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj (f.base x)))
      (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing X.toRingedSpace).obj x)) :=
    (DCAG.RingedSpace.stalkRingMap f.toLRSHom.toShHom x).hom.toAlgebra
  let : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj (f.base x)))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x) :
        Type u) :=
    ((pushforwardStalkRingMap g (f.base x)).hom.comp
      (SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).toRingHom).toAlgebra
  have hB : ∀ r, (RingEquiv.refl _)
      (algebraMap (S.presheaf.stalk (f.base x))
        (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x)) r) =
      algebraMap _ _ ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).symm r) :=
    fun r ↦ congrArg (pushforwardStalkRingMap g (f.base x)).hom
      ((SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).apply_symm_apply r).symm
  exact (AlgebraicGeometry.torIndependent_congr _ _ _ _ _ _
      (SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).symm
      (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm (RingEquiv.refl _)
      (commStalkRingEquiv_symm_stalkMap f x) hB).mp hstalk
/-- Let `f : X ⟶ S` and `g : S' ⟶ S` be Tor independent morphisms of schemes with `g` affine. Then
`Tor_n^{𝒪_{S,f(x)}}(𝒪_{X,x}, (g_*𝒪_{S'})_{f(x)}) = 0` for all `x ∈ X` and `n > 0`. -/
theorem stalkTorVanishing_pushforwardStructureSheaf
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) [IsAffineHom g]
    (hTor : AlgebraicGeometry.TorIndependent f g) :
    DCAG.Cohomology.PullbackSingleTor.StalkTorVanishing f.toLRSHom.toShHom
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit S'.ringCatSheaf)) := by
  intro x n hn
  obtain ⟨-, ⟨V, hV, rfl⟩, hsV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hsV (V.2.preimage f.continuous)
  let := (f.appLE V U hUV).hom.toAlgebra
  let := (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom.toAlgebra
  have hcrit := ((AlgebraicGeometry.torIndependent_tfae f g).out 1 2).mp hTor
  have hring := (RingTheory.TorIndependence.torIndependent_iff_isZero_tor Γ(S, V) Γ(X, U)
    Γ(S', g ⁻¹ᵁ V)).2 (hcrit U hU (g ⁻¹ᵁ V) (hV.preimage g) V hV hUV le_rfl)
  let := DCAG.RingedSpace.structureStalkCommRing S.toRingedSpace (f.base x)
  let := DCAG.RingedSpace.structureStalkCommRing X.toRingedSpace x
  let : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj (f.base x)))
      (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing X.toRingedSpace).obj x)) :=
    (DCAG.RingedSpace.stalkRingMap f.toLRSHom.toShHom x).hom.toAlgebra
  let : Algebra (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing S.toRingedSpace).obj (f.base x)))
      (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (g.base _* S'.presheaf) (f.base x) :
        Type u) :=
    ((pushforwardStalkRingMap g (f.base x)).hom.comp
      (SemilinearStalk.commStalkRingEquiv S.presheaf (f.base x)).toRingHom).toAlgebra
  have hbig := torIndependent_structureSheafRing_stalk f g x
    (torIndependent_stalk f g hV hU hUV x hxU hring)
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor] at hbig
  exact (hbig n hn).of_iso
    (((Tor (ModuleCat.{u} (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing S.toRingedSpace).obj (f.base x)))) n).obj _).mapIso
        (pushforwardStalkModuleIso g (f.base x))).symm

end AlgebraicGeometry
