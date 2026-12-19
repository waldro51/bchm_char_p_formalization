module

public import BCHM.Session2.AxisPair
import BCHM.Session2.ResolutionPencilExtension
import BCHM.Session2.Sections

/-! A common degree for the entire list of local representatives. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn Lattice
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}


variable {Q : Prime X} {p r : ℕ} {b : Fin r → X.F}

def ListAt (P Q : Prime X) (D : Divisor X) (b : Fin r → X.F) (n : ℕ) (x : X.S) : Prop :=
  ∃ (d : ℕ) (f : Fin r → X.F), 0 < d ∧
    (∀ i, Local ((n*d) • D) x (f i)) ∧
    (∃ i, GeneratesAt D (n*d) (f i) x) ∧
    (∀ i, Same P (f i) ((b i)^d) ∧ Same Q (f i) ((b i)^d))

theorem Agrees.power (h : Agrees P Q D v) (l d : ℕ) : Agrees P Q (l • D) (v^d) := by
  intro y hp hq hm
  obtain ⟨hy,r,hr⟩ := h y hp hq hm
  refine ⟨fun hy' => ?_,r^d,by rw [map_pow,hr]⟩
  obtain ⟨R,hR,he⟩ := Set.mem_iUnion₂.mp hy'
  refine hy (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr ?_,he⟩)
  intro hR'
  exact (Finsupp.mem_support_iff.mp hR) (by rw [Finsupp.smul_apply,hR',smul_zero])

theorem scaledJoin [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (h : P.val ⤳ x) (h' : Q.val ⤳ x)
    (hz : D P = 0) (hz' : D Q = 0) (hd : Cartier D)
    (hc : Agrees P Q D v) (hu : Local D x u) (hw : Local D x w)
    (hs : Same P u v) (hs' : Same Q w v) :
    ∃ e : ℕ, 0 < e ∧ ∀ m : ℕ, e ∣ m →
      ∃ f, Local (m • D) x f ∧ Same P f (v^m) ∧ Same Q f (v^m) := by
  obtain ⟨e,f,he,hf,h₁,h₂⟩ := joinOnce hp hx h h' hz hz' hd hc hu hw hs hs'
  refine ⟨e,he,?_⟩
  rintro _ ⟨d,rfl⟩
  rw [Nat.mul_comm e d,mul_smul,Nat.mul_comm d e,pow_mul]
  exact ⟨_,localPow hf d,samePower hx h₁ (regAt hx h hf (by simp [hz])) d,
    samePower hx h₂ (regAt hx h' hf (by simp [hz'])) d⟩

theorem pairList [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (h : P.val ⤳ x) (h' : Q.val ⤳ x)
    (hz : D P = 0) (hz' : D Q = 0) (hd : QCartier D)
    (hc : ∀ i, Agrees P Q D (b i))
    (hu : At P D b n x) (hw : At Q D b n x) : ListAt P Q D b n x := by
  obtain ⟨l,hl,hD⟩ := hd
  obtain ⟨U,a,hU,ha,hf⟩ := hu
  obtain ⟨W,c,hW,hc',hg⟩ := hw
  let d := (a*c)*l
  obtain ⟨f,hf⟩ := hf d (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨g,hg⟩ := hg d (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hd : Cartier ((n*d) • D) := by
    unfold d
    rw [mul_smul,mul_smul]
    exact cartierNat (cartierNat hD _) _
  choose e he hf' using fun i => scaledJoin hp hx h h'
    (by simp [hz]) (by simp [hz']) hd ((hc i).power (n*d) d)
    (sectionOn.mp (hf.1 i) x hU) (sectionOn.mp (hg.1 i) x hW) (hf.2.2 i) (hg.2.2 i)
  let m := ∏ i, e i
  choose w hw hw₁ hw₂ using fun i => hf' i m (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
  have heq : (n*(d*m)) • D = m • (n*d) • D := by
    rw [← mul_smul,Nat.mul_comm m,← mul_assoc]
  refine ⟨d*m,w,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc') hl)
    (Finset.prod_pos fun i _ => he i),fun i => heq.symm ▸ hw i,?_,fun i => ?_⟩
  · obtain ⟨i,hi⟩ := hf.2.1 x h.mem_closure hU
    refine ⟨i,sameGeneration (v := f i ^ m) hx h hz ?_ (heq.symm ▸ hw i) ?_⟩
    · exact sameTrans hx (hw₁ i) (sameSymm hx (samePower hx (hf.2.2 i)
        (regAt hx h (sectionOn.mp (hf.1 i) x hU) (by simp [hz])) m))
    rw [← mul_assoc]
    exact powerGenerates hi _
  rw [pow_mul]
  exact ⟨hw₁ i,hw₂ i⟩

theorem oneList (h : P.val ⤳ x) (hu : At P D b n x) : ListAt P P D b n x := by
  obtain ⟨U,a,hU,ha,hf⟩ := hu
  obtain ⟨f,hf⟩ := hf a dvd_rfl
  exact ⟨a,f,ha,fun i => sectionOn.mp (hf.1 i) x hU,hf.2.1 x h.mem_closure hU,
    fun i => ⟨hf.2.2 i,hf.2.2 i⟩⟩

end BCHM.Comparison.Axis
end
