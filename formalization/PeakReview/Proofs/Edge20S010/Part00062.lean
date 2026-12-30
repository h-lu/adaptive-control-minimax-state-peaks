module

public import PeakReview.Proofs.Edge20S010.Part00055

/-! Terminal root 20. The kernel checks every transition on 162,340 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1977 1939) (Block.part data13_8 0 3459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1977 1939 (by decide +kernel)) (Block.ok.part holds13_8 0 3459 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 704 3213) (Block.part data13_7 0 1977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 704 3213 (by decide +kernel)) (Block.ok.part holds13_7 0 1977 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3691 225) (Block.add data13_5 (Block.part data13_6 0 704)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3691 225 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 704 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2849 1068) (Block.part data13_4 0 3691))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2849 1068 (by decide +kernel)) (Block.ok.part holds13_4 0 3691 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2097 1819) (Block.part data13_3 0 2849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2097 1819 (by decide +kernel)) (Block.ok.part holds13_3 0 2849 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1202 2714) (Block.part data13_2 0 2097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1202 2714 (by decide +kernel)) (Block.ok.part holds13_2 0 2097 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1202 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 3449 543) data12_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 3449 543 (by decide +kernel)) holds12_12)

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 2649 1343) (Block.part data12_11 0 3449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2649 1343 (by decide +kernel)) (Block.ok.part holds12_11 0 3449 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 2207 1785) (Block.part data12_10 0 2649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2207 1785 (by decide +kernel)) (Block.ok.part holds12_10 0 2649 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1805 2187) (Block.part data12_9 0 2207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1805 2187 (by decide +kernel)) (Block.ok.part holds12_9 0 2207 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1458 2534) (Block.part data12_8 0 1805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1458 2534 (by decide +kernel)) (Block.ok.part holds12_8 0 1805 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1245 2747) (Block.part data12_7 0 1458))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1245 2747 (by decide +kernel)) (Block.ok.part holds12_7 0 1458 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 903 3089) (Block.part data12_6 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 903 3089 (by decide +kernel)) (Block.ok.part holds12_6 0 1245 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 657 3335) (Block.part data12_5 0 903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 657 3335 (by decide +kernel)) (Block.ok.part holds12_5 0 903 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 596 3396) (Block.part data12_4 0 657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 596 3396 (by decide +kernel)) (Block.ok.part holds12_4 0 657 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 457 3535) (Block.part data12_3 0 596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 457 3535 (by decide +kernel)) (Block.ok.part holds12_3 0 596 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 276 3716) (Block.part data12_2 0 457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 276 3716 (by decide +kernel)) (Block.ok.part holds12_2 0 457 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 276 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.part data11_11 372 3445)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_11 372 3445 (by decide +kernel))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 609 3208) (Block.part data11_11 0 372))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 609 3208 (by decide +kernel)) (Block.ok.part holds11_11 0 372 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 931 2885) (Block.part data11_10 0 609))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 931 2885 (by decide +kernel)) (Block.ok.part holds11_10 0 609 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 1242 2575) (Block.part data11_9 0 931))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 1242 2575 (by decide +kernel)) (Block.ok.part holds11_9 0 931 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 1458 2358) (Block.part data11_8 0 1242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1458 2358 (by decide +kernel)) (Block.ok.part holds11_8 0 1242 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 1726 2091) (Block.part data11_7 0 1458))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1726 2091 (by decide +kernel)) (Block.ok.part holds11_7 0 1458 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 2042 1775) (Block.part data11_6 0 1726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2042 1775 (by decide +kernel)) (Block.ok.part holds11_6 0 1726 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 2266 1550) (Block.part data11_5 0 2042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2266 1550 (by decide +kernel)) (Block.ok.part holds11_5 0 2042 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 2547 1270) (Block.part data11_4 0 2266))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2547 1270 (by decide +kernel)) (Block.ok.part holds11_4 0 2266 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 2812 1004) (Block.part data11_3 0 2547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2812 1004 (by decide +kernel)) (Block.ok.part holds11_3 0 2547 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3132 685) (Block.part data11_2 0 2812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3132 685 (by decide +kernel)) (Block.ok.part holds11_2 0 2812 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3455 361) (Block.part data11_1 0 3132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3455 361 (by decide +kernel)) (Block.ok.part holds11_1 0 3132 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3455)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3455 (by decide +kernel))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 3132 656) data10_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3132 656 (by decide +kernel)) holds10_12)

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 2441 1347) (Block.part data10_11 0 3132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2441 1347 (by decide +kernel)) (Block.ok.part holds10_11 0 3132 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 1843 1945) (Block.part data10_10 0 2441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1843 1945 (by decide +kernel)) (Block.ok.part holds10_10 0 2441 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 1245 2543) (Block.part data10_9 0 1843))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1245 2543 (by decide +kernel)) (Block.ok.part holds10_9 0 1843 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 674 3114) (Block.part data10_8 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 674 3114 (by decide +kernel)) (Block.ok.part holds10_8 0 1245 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 144 3645) (Block.part data10_7 0 674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 144 3645 (by decide +kernel)) (Block.ok.part holds10_7 0 674 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3689 99) (Block.add data10_5 (Block.part data10_6 0 144)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3689 99 (by decide +kernel)) (Block.ok.add holds10_5 (Block.ok.part holds10_6 0 144 (by decide +kernel))))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3402 386) (Block.part data10_4 0 3689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3402 386 (by decide +kernel)) (Block.ok.part holds10_4 0 3689 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3262 526) (Block.part data10_3 0 3402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3262 526 (by decide +kernel)) (Block.ok.part holds10_3 0 3402 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3137 651) (Block.part data10_2 0 3262))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3137 651 (by decide +kernel)) (Block.ok.part holds10_2 0 3262 (by decide +kernel)))
