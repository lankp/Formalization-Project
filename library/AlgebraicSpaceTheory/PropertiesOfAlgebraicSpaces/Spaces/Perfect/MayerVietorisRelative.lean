/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisRelative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward

/-!
# Relative Mayer–Vietoris

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `(U ⊆ X, V ⟶ X)` an elementary distinguished
square, `P = U ×_X V`, and `a`, `b`, `c` the restrictions of `f` to `U`, `V`, `P`. Every object `E`
of `D(𝒪_X)` has a distinguished triangle
`Rf_* E ⟶ Ra_*(E|_U) ⊕ Rb_*(E|_V) ⟶ Rc_*(E|_P) ⟶ (Rf_* E)[1]`.

## Main results

*
  `PushforwardMayerVietoris.exists_mem_distTriang_mapMayerVietoris_of_shortExact_at_injectives`:
  the triangle of right derived functors for an additive functor `G` and a natural sequence
  `0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0` that is short exact at injective objects.
* `AlgebraicGeometry.Space.exists_mem_distTriang_edsRelativeMayerVietoris`: the triangle for a
  morphism of algebraic spaces.
* `AlgebraicGeometry.Space.exists_quasiIso_isKInjective_injective_modules`: every complex of modules
  has a quasi-isomorphism to a K-injective complex of injective modules.

## Implementation notes

The derived functors are arbitrary, given with their units.

## References

* [Stacks Project, Tag 08JK](https://stacks.math.columbia.edu/tag/08JK)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 0152](https://stacks.math.columbia.edu/tag/0152)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w w' v v' u u'

namespace CategoryTheory.PushforwardMayerVietoris

section MapMayerVietoris

variable {A : Type u} [Category.{v} A] [Abelian A] {C : Type u'} [Category.{v'} C] [Abelian C]
  {ΦU ΦV ΦP : A ⥤ A} [ΦU.Additive] [ΦV.Additive] [ΦP.Additive]
  (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV) (dU : ΦU ⟶ ΦP) (dV : ΦV ⟶ ΦP)
  (hzero : ∀ M, biprod.lift (ηU.app M) (ηV.app M) ≫
    biprod.desc (dU.app M) (-(dV.app M)) = 0)
  (G : A ⥤ C) [G.Additive]

/-- An additive functor maps the composite `X ⟶ Y₁ ⊕ Y₂ ⟶ Z` to the composite of the images. -/
private lemma map_lift_desc_comp {D E : Type*} [Category D] [Category E] [Preadditive D]
    [Preadditive E] [HasBinaryBiproducts D] [HasBinaryBiproducts E] (F : D ⥤ E) [F.Additive]
    {X Y₁ Y₂ Z : D} (a : X ⟶ Y₁) (b : X ⟶ Y₂) (c : Y₁ ⟶ Z) (d : Y₂ ⟶ Z) :
    F.map (biprod.lift a b ≫ biprod.desc c (-d)) =
      biprod.lift (F.map a) (F.map b) ≫ biprod.desc (F.map c) (-F.map d) := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [← F.map_neg, ← biprod.map_lift_mapBiprod F Y₁ Y₂ a b,
    ← biprod.mapBiprod_inv_map_desc F Y₁ Y₂ c (-d), assoc, Iso.hom_inv_id_assoc, F.map_comp]

/-- The image of the complex `X ⟶ Y₁ ⊕ Y₂ ⟶ Z` under an additive functor is the complex of the
images. -/
private def mapLiftDescIso {D E : Type*} [Category D] [Category E] [Preadditive D]
    [Preadditive E] [HasBinaryBiproducts D] [HasBinaryBiproducts E] (F : D ⥤ E) [F.Additive]
    {X Y₁ Y₂ Z : D} {a : X ⟶ Y₁} {b : X ⟶ Y₂} {c : Y₁ ⟶ Z} {d : Y₂ ⟶ Z}
    (h : biprod.lift a b ≫ biprod.desc c (-d) = 0) :
    (ShortComplex.mk _ _ h).map F ≅ ShortComplex.mk (biprod.lift (F.map a) (F.map b))
      (biprod.desc (F.map c) (-F.map d)) (by rw [← map_lift_desc_comp, h, F.map_zero]) :=
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  ShortComplex.isoMk (Iso.refl _) (F.mapBiprod Y₁ Y₂) (Iso.refl _)
    ((id_comp _).trans (biprod.map_lift_mapBiprod F Y₁ Y₂ a b).symm)
    (((congrArg (_ ≫ biprod.desc _ ·) F.map_neg.symm).trans
      (biprod.mapBiprod_hom_desc F Y₁ Y₂ c (-d))).trans (comp_id _).symm)

omit [ΦU.Additive] [ΦV.Additive] [ΦP.Additive] [G.Additive] in
include hzero in
/-- The image `G M ⟶ G Φ_U M ⊕ G Φ_V M ⟶ G Φ_P M` of the Mayer–Vietoris sequence is a complex. -/
lemma zero_map_mayerVietoris (M : A) :
    biprod.lift (G.map (ηU.app M)) (G.map (ηV.app M)) ≫
      biprod.desc (G.map (dU.app M)) (-(G.map (dV.app M))) = 0 := by
  have h := hzero M
  rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero,
    ← G.map_comp, ← G.map_comp, h]

omit [ΦU.Additive] [ΦV.Additive] [ΦP.Additive] in
include hzero in
/-- Let `M` be injective and `0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0` short exact. Then its image under
an additive functor is short exact. -/
lemma shortExact_map_mayerVietoris_at_injective (M : A) (hM : Injective M)
    (hMV : (ShortComplex.mk (biprod.lift (ηU.app M) (ηV.app M))
      (biprod.desc (dU.app M) (-(dV.app M))) (hzero M)).ShortExact) :
    (ShortComplex.mk (biprod.lift (G.map (ηU.app M)) (G.map (ηV.app M)))
      (biprod.desc (G.map (dU.app M)) (-(G.map (dV.app M))))
      (zero_map_mayerVietoris ηU ηV dU dV hzero G M)).ShortExact := by
  have := hM
  exact ShortComplex.shortExact_of_iso (mapLiftDescIso G (hzero M))
    (hMV.splittingOfInjective.map G).shortExact

/-- The morphism of complexes `G K ⟶ G Φ K` that a transformation `𝟭 ⟶ Φ` gives. -/
def mapUnitCochainMap {Φ : A ⥤ A} [Φ.Additive] (η : 𝟭 A ⟶ Φ) (K : CochainComplex A ℤ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((Φ ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K where
  f n := G.map (η.app (K.X n))
  comm' i j _ := by
    dsimp
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (η.naturality (K.d i j)).symm

/-- The component of `mapUnitCochainMap G η K` in degree `n` is `G` applied to `η` at `K^n`. -/
@[simp]
lemma mapUnitCochainMap_f {Φ : A ⥤ A} [Φ.Additive] (η : 𝟭 A ⟶ Φ)
    (K : CochainComplex A ℤ) (n : ℤ) :
    (mapUnitCochainMap G η K).f n = G.map (η.app (K.X n)) :=
  rfl

variable [HasDerivedCategory.{w'} C]

include hzero in
/-- If the image under `G` of the Mayer–Vietoris sequence is short exact at each term of a complex
`K`, then `K` has a distinguished triangle `G K ⟶ G Φ_U K ⊕ G Φ_V K ⟶ G Φ_P K ⟶ (G K)[1]`. -/
theorem mem_distTriang_mapMayerVietoris_of_degreewise_shortExact (K : CochainComplex A ℤ)
    (hex : ∀ n : ℤ, (ShortComplex.mk
      (biprod.lift (G.map (ηU.app (K.X n))) (G.map (ηV.app (K.X n))))
      (biprod.desc (G.map (dU.app (K.X n))) (-(G.map (dV.app (K.X n)))))
      (zero_map_mayerVietoris ηU ηV dU dV hzero G (K.X n))).ShortExact) :
    ∃ δ, Triangle.mk
        (biprod.lift (DerivedCategory.Q.map (mapUnitCochainMap G ηU K))
          (DerivedCategory.Q.map (mapUnitCochainMap G ηV K)))
        (biprod.desc
          (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
            (Functor.whiskerRight dU G) (ComplexShape.up ℤ)).app K))
          (-(DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
            (Functor.whiskerRight dV G) (ComplexShape.up ℤ)).app K))))
        δ ∈ distTriang (DerivedCategory C) := by
  simp only [← Functor.map_neg]
  exact exists_mem_distTriang_biprod_of_shortExact (mapUnitCochainMap G ηU K)
    (mapUnitCochainMap G ηV K)
    ((NatTrans.mapHomologicalComplex (Functor.whiskerRight dU G) (ComplexShape.up ℤ)).app K)
    (-(NatTrans.mapHomologicalComplex (Functor.whiskerRight dV G) (ComplexShape.up ℤ)).app K)
    (fun n ↦ zero_map_mayerVietoris ηU ηV dU dV hzero G (K.X n)) hex

end MapMayerVietoris

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] {C : Type u'} [Category.{v'} C] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} C]

/-- If every complex has a quasi-isomorphism to a K-injective complex of injective objects, then
every object of the derived category is represented by such a complex. -/
lemma exists_isKInjective_injective_representative
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (i : K ⟶ J),
      J.IsKInjective ∧ QuasiIso i ∧ ∀ n, Injective (J.X n))
    (E : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧ (∀ n, Injective (I.X n)) ∧
      Nonempty (DerivedCategory.Q.obj I ≅ E) := by
  obtain ⟨I, i, hI, hi, hinj⟩ := hres (DerivedCategory.Q.objPreimage E)
  have := hi
  exact ⟨I, hI, hinj, ⟨(asIso (DerivedCategory.Q.map i)).symm ≪≫
    DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- For additive functors `F ≅ Ψ`, a K-injective complex `I` that represents `E`, and a right
derived functor `R` of `Ψ`, the complex `F I` represents `R E`. -/
private def mapObjIsoRightDerivedObj
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (i : K ⟶ J),
      J.IsKInjective ∧ QuasiIso i ∧ ∀ n, Injective (J.X n))
    {I : CochainComplex A ℤ} (hI : I.IsKInjective) {E : DerivedCategory A}
    (e : DerivedCategory.Q.obj I ≅ E) {F Ψ : A ⥤ C} [F.Additive] [Ψ.Additive] (θ : F ≅ Ψ)
    (R : DerivedCategory A ⥤ DerivedCategory C)
    (α : Ψ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (hR : R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅ R.obj E :=
  DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex θ (ComplexShape.up ℤ)).app I) ≪≫
    rightDerivedObjIsoOfKInjective
      (fun K ↦ let ⟨J, i, hJ, hi, _⟩ := hres K; ⟨J, i, hJ, hi⟩) _ inferInstance R α hR I hI ≪≫
    R.mapIso e

variable {ΦU ΦV ΦP : A ⥤ A} [ΦU.Additive] [ΦV.Additive] [ΦP.Additive]
  (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV) (dU : ΦU ⟶ ΦP) (dV : ΦV ⟶ ΦP)
  (hzero : ∀ M, biprod.lift (ηU.app M) (ηV.app M) ≫
    biprod.desc (dU.app M) (-(dV.app M)) = 0)
  (G : A ⥤ C) [G.Additive]
  {ΨX ΨU ΨV ΨP : A ⥤ C} [ΨX.Additive] [ΨU.Additive] [ΨV.Additive] [ΨP.Additive]
  (θX : G ≅ ΨX) (θU : ΦU ⋙ G ≅ ΨU) (θV : ΦV ⋙ G ≅ ΨV) (θP : ΦP ⋙ G ≅ ΨP)

include hzero θX θU θV θP in
/-- Let `0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0` be a natural sequence that is short exact at injective
objects, and `G` an additive functor. If every complex has a quasi-isomorphism to a K-injective
complex of injective objects, then every object `E` of the derived category has a distinguished
triangle `RG E ⟶ R(G Φ_U) E ⊕ R(G Φ_V) E ⟶ R(G Φ_P) E ⟶ (RG E)[1]`. -/
theorem exists_mem_distTriang_mapMayerVietoris_of_shortExact_at_injectives
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (i : K ⟶ J),
      J.IsKInjective ∧ QuasiIso i ∧ ∀ n, Injective (J.X n))
    (hMV : ∀ M, Injective M → (ShortComplex.mk (biprod.lift (ηU.app M) (ηV.app M))
      (biprod.desc (dU.app M) (-(dV.app M))) (hzero M)).ShortExact)
    (RX RU RV RP : DerivedCategory A ⥤ DerivedCategory C)
    (αX : ΨX.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RX)
    (αU : ΨU.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RU)
    (αV : ΨV.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RV)
    (αP : ΨP.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RP)
    (hRX : RX.IsRightDerivedFunctor αX (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (hRU : RU.IsRightDerivedFunctor αU (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (hRV : RV.IsRightDerivedFunctor αV (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (hRP : RP.IsRightDerivedFunctor αP (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (E : DerivedCategory A) :
    ∃ (fU : RX.obj E ⟶ RU.obj E) (fV : RX.obj E ⟶ RV.obj E) (gU : RU.obj E ⟶ RP.obj E)
      (gV : RV.obj E ⟶ RP.obj E) (δ : RP.obj E ⟶ (RX.obj E)⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift fU fV) (biprod.desc gU (-gV)) δ ∈
        distTriang (DerivedCategory C) := by
  obtain ⟨I, hI, hinj, ⟨e⟩⟩ := exists_isKInjective_injective_representative hres E
  obtain ⟨δ, hδ⟩ := mem_distTriang_mapMayerVietoris_of_degreewise_shortExact
    ηU ηV dU dV hzero G I (fun n ↦
      shortExact_map_mayerVietoris_at_injective ηU ηV dU dV hzero G (I.X n) (hinj n)
        (hMV (I.X n) (hinj n)))
  let xX := mapObjIsoRightDerivedObj hres hI e θX RX αX hRX
  let xU := mapObjIsoRightDerivedObj hres hI e θU RU αU hRU
  let xV := mapObjIsoRightDerivedObj hres hI e θV RV αV hRV
  let xP := mapObjIsoRightDerivedObj hres hI e θP RP αP hRP
  refine ⟨xX.inv ≫ DerivedCategory.Q.map (mapUnitCochainMap G ηU I) ≫ xU.hom,
    xX.inv ≫ DerivedCategory.Q.map (mapUnitCochainMap G ηV I) ≫ xV.hom,
    xU.inv ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (Functor.whiskerRight dU G)
      (ComplexShape.up ℤ)).app I) ≫ xP.hom,
    xV.inv ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (Functor.whiskerRight dV G)
      (ComplexShape.up ℤ)).app I) ≫ xP.hom,
    xP.inv ≫ δ ≫ (shiftFunctor _ (1 : ℤ)).map xX.hom,
    isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _ xX.symm
      (biprod.mapIso xU.symm xV.symm) xP.symm ?_ ?_ ?_)⟩
  · refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  · refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  · simp

end Derived

end CategoryTheory.PushforwardMayerVietoris

namespace AlgebraicGeometry.Space

open CategoryTheory.PushforwardMayerVietoris

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- Every complex of modules on an algebraic space has a quasi-isomorphism to a K-injective complex
of injective modules. -/
theorem exists_quasiIso_isKInjective_injective_modules (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (K : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) :
    ∃ (I : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) (g : K ⟶ I),
      I.IsKInjective ∧ QuasiIso g ∧ ∀ n, Injective (I.X n) := by
  have hgr : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    isGrothendieckAbelian_modules B S hS F hF
  obtain ⟨R⟩ := DCAG.Injectives.exists_functorial_quasiIso_isKInjective.{u}
    (Modules.{u, u} B S hS F hF)
  exact ⟨R.functor.obj K, R.inclusion.app K, R.isKInjective K, R.quasiIso K, R.injective K⟩

/-- An additive functor between categories of modules on algebraic spaces has a right derived
functor. -/
theorem hasRightDerivedFunctor_mapMayerVietorisFunctor_modules
    {X Z : AlgebraicSpaces B S hS}
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Z.1 Z.2)]
    (Φ : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) [Φ.Additive] :
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) :=
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u + 1, u + 1, u + 1, u + 1, u + 1, u + 1}
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2)).1
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable {Z : AlgebraicSpaces B S hS} (f : W ⟶ Z)

/-- The functor `f_* j_{U,*}(-|_U)` is `a_*(-|_U)` for `a = f|_U`. -/
def edsRestrictPushOpenPushforwardIso :
    edsRestrictPushOpen B S hS hsq ⋙ modulePushforward B S hS f ≅
      etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙
        modulePushforward B S hS (edsOpenHom B S hS hsq ≫ f) :=
  Functor.isoWhiskerLeft _ (modulePushforwardCompIso B S hS (edsOpenHom B S hS hsq) f)

/-- The functor `f_* j_{V,*}(-|_V)` is `b_*(-|_V)` for `b = f|_V`. -/
def edsRestrictPushEtalePushforwardIso :
    edsRestrictPushEtale B S hS hsq ⋙ modulePushforward B S hS f ≅
      etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙
        modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ f) :=
  Functor.isoWhiskerLeft _ (modulePushforwardCompIso B S hS (edsEtaleHom B S hS hsq) f)

/-- The functor `f_* j_{P,*}(-|_P)` is `c_*(-|_P)` for `P = U ×_X V` and `c = f|_P`. -/
def edsRestrictPushInterPushforwardIso :
    edsRestrictPushInter B S hS hsq ⋙ modulePushforward B S hS f ≅
      etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙
        modulePushforward B S hS (edsInterHom B S hS hsq ≫ f) :=
  Functor.isoWhiskerLeft _ (modulePushforwardCompIso B S hS (edsInterHom B S hS hsq) f)

end Square

section Unconditional

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

variable {Z : AlgebraicSpaces B S hS} (f : W ⟶ Z)
  [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS W.1 W.2)]
  [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Z.1 Z.2)]

include adjU adjV adjP in
/-- The statement of `exists_mem_distTriang_edsRelativeMayerVietoris`, from left adjoints of the
three restrictions. -/
theorem exists_mem_distTriang_edsRelativeMayerVietoris_of_shriek
    (RX RU RV RP : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αX : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RX)
    (αU : (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙
        modulePushforward B S hS (edsOpenHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RU)
    (αV : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙
        modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RV)
    (αP : (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙
        modulePushforward B S hS (edsInterHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RP)
    (hRX : RX.IsRightDerivedFunctor αX
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRU : RU.IsRightDerivedFunctor αU
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRV : RV.IsRightDerivedFunctor αV
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRP : RP.IsRightDerivedFunctor αP
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ (fU : RX.obj E ⟶ RU.obj E) (fV : RX.obj E ⟶ RV.obj E) (gU : RU.obj E ⟶ RP.obj E)
      (gV : RV.obj E ⟶ RP.obj E) (δ : RP.obj E ⟶ (RX.obj E)⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift fU fV) (biprod.desc gU (-gV)) δ ∈
        distTriang (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  exists_mem_distTriang_mapMayerVietoris_of_shortExact_at_injectives
    (edsAdjOpen B S hS hsq).unit (edsAdjEtale B S hS hsq).unit
    (conjugateEquiv ((edsAdjOpen B S hS hsq).comp adjU)
      ((edsAdjInter B S hS hsq).comp adjP) (edsShriekOpenComparison B S hS hsq adjU adjP))
    (conjugateEquiv ((edsAdjEtale B S hS hsq).comp adjV)
      ((edsAdjInter B S hS hsq).comp adjP) (edsShriekEtaleComparison B S hS hsq adjV adjP))
    (zero_edsRestrictPushMayerVietoris B S hS hsq adjU adjV adjP
      (edsShriekOpenComparison B S hS hsq adjU adjP)
      (edsShriekEtaleComparison B S hS hsq adjV adjP)
      (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP))
    (modulePushforward B S hS f)
    (Iso.refl _) (edsRestrictPushOpenPushforwardIso B S hS hsq f)
    (edsRestrictPushEtalePushforwardIso B S hS hsq f)
    (edsRestrictPushInterPushforwardIso B S hS hsq f)
    (exists_quasiIso_isKInjective_injective_modules B S hS W.1 W.2)
    (fun M _ ↦ shortExact_edsRestrictPushMayerVietorisComparison B S hS hsq adjU adjV adjP M)
    RX RU RV RP αX αU αV αP hRX hRU hRV hRP E

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces, `(U ⊆ X, V ⟶ X)` an elementary distinguished
square, `P = U ×_X V`, and `a`, `b`, `c` the restrictions of `f` to `U`, `V`, `P`. Every object `E`
of `D(𝒪_X)` has a distinguished triangle
`Rf_* E ⟶ Ra_*(E|_U) ⊕ Rb_*(E|_V) ⟶ Rc_*(E|_P) ⟶ (Rf_* E)[1]`. -/
@[stacks 08JK "distinguished triangle"]
theorem exists_mem_distTriang_edsRelativeMayerVietoris
    (RX RU RV RP : DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2))
    (αX : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RX)
    (αU : (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙
        modulePushforward B S hS (edsOpenHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RU)
    (αV : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙
        modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RV)
    (αP : (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙
        modulePushforward B S hS (edsInterHom B S hS hsq ≫ f)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RP)
    (hRX : RX.IsRightDerivedFunctor αX
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRU : RU.IsRightDerivedFunctor αU
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRV : RV.IsRightDerivedFunctor αV
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (hRP : RP.IsRightDerivedFunctor αP
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ (fU : RX.obj E ⟶ RU.obj E) (fV : RX.obj E ⟶ RV.obj E) (gU : RU.obj E ⟶ RP.obj E)
      (gV : RV.obj E ⟶ RP.obj E) (δ : RP.obj E ⟶ (RX.obj E)⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift fU fV) (biprod.desc gU (-gV)) δ ∈
        distTriang (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  exists_mem_distTriang_edsRelativeMayerVietoris_of_shriek B S hS hsq
    (etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq))
    f RX RU RV RP αX αU αV αP hRX hRU hRV hRP E

end Unconditional

end AlgebraicGeometry.Space
