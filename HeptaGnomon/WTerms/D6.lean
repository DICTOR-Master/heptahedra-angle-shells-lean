module

public import HeptaGnomon.WTerms.D5

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 6: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 801 + 6 × 1 + 6 × 1 = 9624`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_6`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD6wconee0 : List ℕ := [
  20012, 20112, 20013, 10212, 212, 213, 10014, 114, 210, 20210, 20310, 20211, 10410, 410, 411, 10212, 312, 212, 408, 20408, 20508, 20409, 10608, 608,
  609, 10410, 510, 410, 606, 20606, 20706, 20607, 10806, 806, 807, 10608, 708, 608, 804, 20805, 1004, 1005, 10806, 906, 806, 1004, 20010, 40010,
  40110, 40011, 30210, 20210, 20211, 30012, 20112, 20012, 20208, 40208, 40308, 40209, 30408, 20408, 20409, 30210, 20310, 20210, 20406, 40406, 40506, 40407, 30606, 20606,
  20607, 30408, 20508, 20408, 20604, 20805, 30606, 20706, 20606, 40008, 60008, 60108, 60009, 50208, 40208, 40209, 50010, 40110, 40010, 40206, 60206, 60306, 60207, 50406,
  40406, 40407, 50208, 40308, 40208, 50406, 40506, 40406, 60006, 80006, 80007, 70206, 60206, 60207, 70008, 60108, 60008, 70206, 60306, 60206, 80006, 20212, 212, 112,
  211, 10012, 20012, 20011, 10210, 20110, 20210, 20410, 410, 310, 409, 10210, 20210, 20209, 10408, 20308, 20408, 20608, 608, 508, 607, 10408, 20408, 20407,
  10606, 20506, 20606, 20806, 806, 706, 805, 10606, 20606, 20605, 10804, 1004, 904, 10804, 40210, 20210, 20110, 20209, 30010, 40010, 40009, 30208, 40108, 40208,
  40408, 20408, 20308, 20407, 30208, 40208, 40207, 30406, 40306, 40406, 40606, 20606, 20506, 20605, 30406, 40406, 40405, 60208, 40208, 40108, 40207, 50008, 60008, 60007,
  50206, 60106, 60206, 60406, 40406, 40306, 40405, 50206, 60206, 60206, 60106, 70006, 80006]
/-- Part 1 of `wcone_6`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD6wconee1 : List ℕ := [
  20012, 20112, 20013, 10212, 10014, 20210, 20310, 20211, 10410, 10212, 20408, 20508, 20409, 10608, 10410, 20606, 20706, 20607, 10806, 10608, 20804, 20904, 20805, 11004,
  10806, 21002, 21102, 21003, 11202, 11004, 11202, 20010, 40010, 40110, 40011, 30210, 20210, 20211, 30012, 20112, 20012, 20208, 40208, 40308, 40209, 30408, 20408, 20409,
  30210, 20310, 20210, 20406, 40406, 40506, 40407, 30606, 20606, 20607, 30408, 20508, 20408, 20604, 40604, 40704, 40605, 30804, 20804, 20805, 30606, 20706, 20606, 20802,
  40803, 21002, 21003, 30804, 20904, 20804, 21102, 21002, 40008, 60008, 60108, 60009, 50208, 40208, 40209, 50010, 40110, 40010, 40206, 60206, 60306, 60207, 50406, 40406,
  40407, 50208, 40308, 40208, 40404, 60405, 50604, 40604, 40605, 50406, 40506, 40406, 40803, 50604, 40704, 40604, 60006, 80006, 80106, 80007, 70206, 60206, 60207, 70008,
  60108, 60008, 60405, 70206, 60306, 60206, 80106, 80006, 20212, 10012, 20012, 20011, 10210, 20110, 20210, 20410, 10210, 20210, 20209, 10408, 20308, 20408, 20608, 10408,
  20408, 20407, 10606, 20506, 20606, 20806, 10606, 20606, 20605, 10804, 20704, 20804, 21004, 10804, 20804, 20803, 11002, 20902, 21002, 21202, 11002, 21002, 40210, 20210,
  20110, 20209, 30010, 40010, 40009, 30208, 40108, 40208, 40408, 20408, 20308, 20407, 30208, 40208, 40207, 30406, 40306, 40406, 40606, 20606, 20506, 20605, 30406, 40406,
  40405, 30604, 40504, 40604, 40804, 20804, 20704, 20803, 30604, 40604, 40603, 21002, 20902, 60208, 40208, 40108, 40207, 50008, 60008, 60007, 50206, 60106, 60206, 60406,
  40406, 40306, 40405, 50206, 60206, 60205, 50404, 40604, 40504, 40603, 50404, 80206, 60206, 60106, 60205, 70006, 80006]
/-- Part 2 of `wcone_6`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD6wconee2 : List ℕ := [
  12, 20012, 20112, 20013, 10212, 212, 213, 10014, 114, 14, 210, 20210, 20310, 20211, 10410, 410, 411, 10212, 312, 212, 408, 20408, 20508, 20409,
  10608, 608, 609, 10410, 510, 410, 20606, 20706, 20607, 10806, 10608, 708, 608, 20804, 20904, 20805, 10806, 20010, 40010, 40110, 40011, 30210, 20210, 20211,
  30012, 20112, 20012, 20208, 40208, 40308, 40209, 30408, 20408, 20409, 30210, 20310, 20210, 20406, 40406, 40506, 40407, 30606, 20606, 20607, 30408, 20508, 20408, 20604,
  40604, 40704, 40605, 30804, 20804, 20805, 30606, 20706, 20606, 20802, 40802, 40902, 40803, 31002, 30804, 20904, 20804, 41000, 41100, 41001, 31002, 40008, 60008, 60108,
  60009, 50208, 40208, 40209, 50010, 40110, 40010, 40206, 60206, 60306, 60207, 50406, 40406, 40407, 50208, 40308, 40208, 40404, 60404, 60504, 60405, 50604, 40604, 40605,
  50406, 40506, 40406, 40602, 60602, 60702, 60603, 50802, 40802, 40803, 50604, 40704, 40604, 40800, 60800, 60900, 60801, 51000, 41000, 41001, 50802, 40902, 40802, 60006,
  80006, 80106, 80007, 70206, 60206, 60207, 70008, 60108, 60008, 60204, 80204, 80304, 80205, 70404, 60404, 60405, 70206, 60306, 60206, 60402, 80402, 80502, 80403, 70602,
  60602, 60603, 70404, 60504, 60404, 60600, 80600, 80700, 80601, 70800, 60800, 60801, 70602, 60702, 60602, 80004, 100004, 100104, 100005, 90204, 80204, 80205, 90006, 80106,
  80006, 80202, 100202, 100302, 100203, 90402, 80402, 80403, 90204, 80304, 80204, 80400, 100400, 100500, 100401, 90600, 80600, 80601, 90402, 80502, 80402, 100002, 120002, 120102,
  120003, 110202, 100202, 100203, 110004, 100104, 100004, 100200, 120200, 120300, 120201, 110400, 100400, 100401, 110202, 100302, 100202, 140100, 140001, 130200, 120200, 120201, 130002, 120102,
  120002, 20212, 212, 112, 211, 10012, 20012, 20011, 10210, 20110, 20210, 20410, 410, 310, 409, 10210, 20210, 20209, 10408, 20308, 20408, 20608, 608, 508,
  607, 10408, 20408, 20407, 10606, 20506, 20606, 20806, 10606, 20606, 20605, 20704, 20804, 21004, 20804, 20803, 40210, 20210, 20110, 20209, 30010, 40010, 40009, 30208,
  40108, 40208, 40408, 20408, 20308, 20407, 30208, 40208, 40207, 30406, 40306, 40406, 40606, 20606, 20506, 20605, 30406, 40406, 40405, 30604, 40504, 40604, 40804, 20804,
  20704, 20803, 30604, 40604, 40603, 30802, 40702, 40802, 41002, 30802, 40802, 40801, 40900, 41000, 60208, 40208, 40108, 40207, 50008, 60008, 60007, 50206, 60106, 60206,
  60406, 40406, 40306, 40405, 50206, 60206, 60205, 50404, 60304, 60404, 60604, 40604, 40504, 40603, 50404, 60404, 60403, 50602, 60502, 60602, 60802, 40802, 40702, 40801,
  50602, 60602, 60601, 50800, 60700, 60800, 80206, 60206, 60106, 60205, 70006, 80006, 80005, 70204, 80104, 80204, 80404, 60404, 60304, 60403, 70204, 80204, 80203, 70402,
  80302, 80402, 80602, 60602, 60502, 60601, 70402, 80402, 80401, 70600, 80500, 80600, 100204, 80204, 80104, 80203, 90004, 100004, 100003, 90202, 100102, 100202, 100402, 80402,
  80302, 80401, 90202, 100202, 100201, 90400, 100300, 100400, 120202, 100202, 100102, 100201, 110002, 120002, 120001, 110200, 120100, 120200]
/-- Part 3 of `wcone_6`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD6wconee3 : List ℕ := [
  20112, 10212, 212, 213, 114, 210, 20210, 20310, 20211, 10410, 410, 411, 10212, 312, 212, 408, 20408, 20508, 20409, 10608, 608, 609, 10410, 510,
  410, 606, 20606, 20706, 20607, 10806, 806, 807, 10608, 708, 608, 804, 20804, 20904, 20805, 11004, 1004, 1005, 10806, 906, 806, 21002, 21102, 21003,
  11004, 1004, 40110, 30210, 20210, 20211, 20112, 20208, 40208, 40308, 40209, 30408, 20408, 20409, 30210, 20310, 20210, 20406, 40406, 40506, 40407, 30606, 20606, 20607,
  30408, 20508, 20408, 20604, 40604, 40704, 40605, 30804, 20804, 20805, 30606, 20706, 20606, 20802, 40802, 40902, 40803, 31002, 21002, 21003, 30804, 20904, 20804, 41000,
  41100, 41001, 31002, 21102, 21002, 60108, 50208, 40208, 40209, 40110, 40206, 60206, 60306, 60207, 50406, 40406, 40407, 50208, 40308, 40208, 40404, 60404, 60504, 60405,
  50604, 40604, 40605, 50406, 40506, 40406, 40602, 60602, 60702, 60603, 50802, 40802, 40803, 50604, 40704, 40604, 40800, 60800, 60900, 60801, 51000, 41000, 41001, 50802,
  40902, 40802, 80106, 70206, 60206, 60207, 60108, 60204, 80204, 80304, 80205, 70404, 60404, 60405, 70206, 60306, 60206, 60402, 80402, 80502, 80403, 70602, 60602, 60603,
  70404, 60504, 60404, 60600, 80600, 80700, 80601, 70800, 60800, 60801, 70602, 60702, 60602, 100104, 90204, 80204, 80205, 80106, 80202, 100202, 100302, 100203, 90402, 80402,
  80403, 90204, 80304, 80204, 80400, 100400, 100500, 100401, 90600, 80600, 80601, 90402, 80502, 80402, 120102, 110202, 100202, 100203, 100104, 100200, 120200, 120300, 120201, 110400,
  100400, 100401, 110202, 100302, 100202, 140100, 130200, 120200, 120201, 120102, 20212, 212, 112, 211, 10210, 20110, 20210, 20410, 410, 310, 409, 10210, 20210, 20209,
  10408, 20308, 20408, 20608, 608, 508, 607, 10408, 20408, 20407, 10606, 20506, 20606, 20806, 806, 706, 805, 10606, 20606, 20605, 10804, 20704, 20804, 21004,
  1004, 904, 10804, 20804, 20803, 20902, 21002, 21002, 40210, 20210, 20110, 20209, 30208, 40108, 40208, 40408, 20408, 20308, 20407, 30208, 40208, 40207, 30406, 40306,
  40406, 40606, 20606, 20506, 20605, 30406, 40406, 40405, 30604, 40504, 40604, 40804, 20804, 20704, 20803, 30604, 40604, 40603, 30802, 40702, 40802, 41002, 21002, 20902,
  30802, 40802, 40801, 40900, 41000, 60208, 40208, 40108, 40207, 50206, 60106, 60206, 60406, 40406, 40306, 40405, 50206, 60206, 60205, 50404, 60304, 60404, 60604, 40604,
  40504, 40603, 50404, 60404, 60403, 50602, 60502, 60602, 60802, 40802, 40702, 40801, 50602, 60602, 60601, 50800, 60700, 60800, 80206, 60206, 60106, 60205, 70204, 80104,
  80204, 80404, 60404, 60304, 60403, 70204, 80204, 80203, 70402, 80302, 80402, 80602, 60602, 60502, 60601, 70402, 80402, 80401, 70600, 80500, 80600, 100204, 80204, 80104,
  80203, 90202, 100102, 100202, 100402, 80402, 80302, 80401, 90202, 100202, 100201, 90400, 100300, 100400, 120202, 100202, 100102, 100201, 110200, 120100, 120200]
/-- Part 4 of `wcone_6`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD6wconee4 : List ℕ := [
  20706, 10806, 806, 807, 804, 20804, 20904, 20805, 11004, 1004, 1005, 10806, 906, 806, 1002, 21002, 21102, 21003, 11202, 1202, 1203, 11004, 1104, 1004,
  1200, 21200, 21300, 21201, 11400, 1400, 1401, 11202, 1302, 1202, 20604, 40604, 40704, 40605, 30804, 20804, 20805, 20706, 20802, 40802, 40902, 40803, 31002, 21002,
  21003, 30804, 20904, 20804, 21000, 41000, 41100, 41001, 31200, 21200, 21201, 31002, 21102, 21002, 60504, 50604, 40604, 40605, 40602, 60602, 60702, 60603, 50802, 40802,
  40803, 50604, 40704, 40604, 40800, 60800, 60900, 60801, 51000, 41000, 41001, 50802, 40902, 40802, 60402, 80402, 80502, 80403, 70602, 60602, 60603, 60504, 60600, 80600,
  80700, 80601, 70800, 60800, 60801, 70602, 60702, 60602, 100302, 90402, 80402, 80403, 80400, 100400, 100500, 100401, 90600, 80600, 80601, 90402, 80502, 80402, 100200, 120200,
  120300, 120201, 110400, 100400, 100401, 100302, 140100, 130200, 120200, 120201, 20806, 806, 706, 805, 20605, 10804, 20704, 20804, 21004, 1004, 904, 1003, 10804, 20804,
  20803, 11002, 20902, 21002, 21202, 1202, 1102, 1201, 11002, 21002, 21001, 11200, 21100, 21200, 20605, 30604, 40504, 40604, 40804, 20804, 20704, 20803, 30604, 40604,
  40603, 30802, 40702, 40802, 41002, 21002, 20902, 21001, 30802, 40802, 40801, 31000, 40900, 41000, 60604, 40604, 40504, 40603, 60403, 50602, 60502, 60602, 60802, 40802,
  40702, 40801, 50602, 60602, 60601, 50800, 60700, 60800, 60403, 70402, 80302, 80402, 80602, 60602, 60502, 60601, 70402, 80402, 80401, 70600, 80500, 80600, 100402, 80402,
  80302, 80401, 100201, 90400, 100300, 100400, 100201, 110200, 120100, 120200]
/-- Part 5 of `wcone_6`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD6wconee5 : List ℕ := [
  12, 20012, 20112, 20013, 10212, 212, 213, 10014, 114, 14, 210, 20210, 20310, 20211, 10410, 410, 411, 10212, 312, 212, 408, 608, 609, 10410,
  510, 410, 708, 608, 20010, 20210, 20211, 30012, 20112, 20012, 20310, 20210, 20212, 212, 112, 211, 10012, 20012, 20011, 10210, 20110, 20210, 410, 310,
  409, 10210, 20210, 20209, 10408, 608, 508, 607, 10408, 20210, 20110, 20209, 30010]
/-- Part 6 of `wcone_6`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD6wconee6 : List ℕ := [
  12, 20012, 20112, 20013, 10212, 212, 213, 10014, 114, 14, 210, 411, 10212, 312, 212, 20010, 30012, 20112, 20012, 20212, 212, 112, 211, 10012,
  20012, 20011, 10210, 20110, 310, 10210, 20110, 30010]
/-- Part 7 of `wcone_6`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD6wconee7 : List ℕ := [
  12, 20012, 20112, 20013, 10212, 212, 213, 10014, 114, 14, 210, 20210, 20310, 20211, 10410, 411, 10212, 312, 212, 20408, 20409, 10410, 20010, 40010,
  40110, 40011, 30210, 20210, 20211, 30012, 20112, 20012, 20208, 40208, 40308, 40209, 30408, 20408, 20409, 30210, 20310, 20210, 40406, 40506, 40407, 30408, 20408, 40008,
  60008, 60108, 60009, 50208, 40208, 40209, 50010, 40110, 40010, 40206, 60206, 60306, 60207, 50406, 40406, 40407, 50208, 40308, 40208, 40404, 60404, 60504, 60405, 50406,
  40506, 40406, 60006, 80006, 80106, 80007, 70206, 60206, 60207, 70008, 60108, 60008, 60204, 80204, 80304, 80205, 70404, 60404, 60405, 70206, 60306, 60206, 60402, 80402,
  80502, 80403, 70404, 60504, 60404, 80601, 80004, 100004, 100104, 100005, 90204, 80204, 80205, 90006, 80106, 80006, 80202, 100202, 100302, 100203, 90402, 80402, 80403, 90204,
  80304, 80204, 80400, 100400, 100500, 100401, 90600, 80601, 90402, 80502, 80402, 100002, 120002, 120102, 120003, 110202, 100202, 100203, 110004, 100104, 100004, 100200, 120200, 120300,
  120201, 110400, 100400, 100401, 110202, 100302, 100202, 140100, 140001, 130200, 120200, 120201, 130002, 120102, 120002, 20212, 212, 112, 211, 10012, 20012, 20011, 10210, 20110,
  20210, 20410, 310, 10210, 20210, 20209, 20308, 20408, 20408, 20407, 40210, 20210, 20110, 20209, 30010, 40010, 40009, 30208, 40108, 40208, 40408, 20408, 20308, 20407,
  30208, 40208, 40207, 30406, 40306, 40406, 30406, 40406, 40405, 60208, 40208, 40108, 40207, 50008, 60008, 60007, 50206, 60106, 60206, 60406, 40406, 40306, 40405, 50206,
  60206, 60205, 50404, 60304, 60404, 50404, 60404, 60403, 60502, 80206, 60206, 60106, 60205, 70006, 80006, 80005, 70204, 80104, 80204, 80404, 60404, 60304, 60403, 70204,
  80204, 80203, 70402, 80302, 80402, 80602, 60502, 70402, 80402, 80401, 80500, 100204, 80204, 80104, 80203, 90004, 100004, 100003, 90202, 100102, 100202, 100402, 80402, 80302,
  80401, 90202, 100202, 100201, 90400, 100300, 100400, 120202, 100202, 100102, 100201, 110002, 120002, 120001, 110200, 120100, 120200]
/-- Part 8 of `wcone_6`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD6wconee8 : List ℕ := [
  20112, 40110, 30210, 20112, 40208, 40209, 30210, 60108, 50208, 40208, 40209, 40110, 40206, 60206, 60306, 60207, 50208, 40208, 60404, 60405, 80106, 70206, 60206, 60207,
  60108, 60204, 80204, 80304, 80205, 70404, 60404, 60405, 70206, 60306, 60206, 60402, 80402, 80502, 80403, 70404, 60404, 100104, 90204, 80204, 80205, 80106, 80202, 100202,
  100302, 100203, 90402, 80402, 80403, 90204, 80304, 80204, 80400, 100400, 100500, 100401, 90600, 90402, 80502, 80402, 120102, 110202, 100202, 100203, 100104, 100200, 120200, 120300,
  120201, 110400, 100400, 100401, 110202, 100302, 100202, 140100, 130200, 120200, 120201, 120102, 20110, 40210, 20110, 30208, 40108, 40208, 30208, 40208, 40207, 60208, 40208, 40108,
  40207, 50206, 60106, 60206, 60406, 50206, 60206, 60205, 60304, 60404, 60404, 60403, 80206, 60206, 60106, 60205, 70204, 80104, 80204, 80404, 60404, 60304, 60403, 70204,
  80204, 80203, 70402, 80302, 80402, 70402, 80402, 80401, 80500, 100204, 80204, 80104, 80203, 90202, 100102, 100202, 100402, 80402, 80302, 80401, 90202, 100202, 100201, 90400,
  100300, 100400, 120202, 100202, 100102, 100201, 110200, 120100, 120200]
/-- Part 9 of `wcone_6`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD6wconee9 : List ℕ := [
  20706, 10806, 806, 807, 804, 20804, 20904, 20805, 11004, 1004, 1005, 10806, 906, 806, 1002, 21002, 21102, 21003, 11202, 1202, 1203, 11004, 1104, 1004,
  1200, 21200, 21300, 21201, 11400, 1400, 1401, 11202, 1302, 1202, 20604, 40604, 40704, 40605, 30804, 20804, 20805, 20706, 20802, 40802, 40902, 40803, 31002, 21002,
  21003, 30804, 20904, 20804, 21000, 41000, 41100, 41001, 31200, 21200, 21201, 31002, 21102, 21002, 60504, 50604, 40604, 40605, 40602, 60602, 60702, 60603, 50802, 40802,
  40803, 50604, 40704, 40604, 40800, 60800, 60900, 60801, 51000, 41000, 41001, 50802, 40902, 40802, 60402, 80402, 80502, 80403, 70602, 60602, 60603, 60504, 60600, 80600,
  80700, 80601, 70800, 60800, 60801, 70602, 60702, 60602, 100302, 90402, 80402, 80403, 80400, 100400, 100500, 100401, 90600, 80600, 80601, 90402, 80502, 80402, 100200, 120200,
  120300, 120201, 110400, 100400, 100401, 100302, 140100, 130200, 120200, 120201, 20806, 806, 706, 805, 20605, 10804, 20704, 20804, 21004, 1004, 904, 1003, 10804, 20804,
  20803, 11002, 20902, 21002, 21202, 1202, 1102, 1201, 11002, 21002, 21001, 11200, 21100, 21200, 20605, 30604, 40504, 40604, 40804, 20804, 20704, 20803, 30604, 40604,
  40603, 30802, 40702, 40802, 41002, 21002, 20902, 21001, 30802, 40802, 40801, 31000, 40900, 41000, 60604, 40604, 40504, 40603, 60403, 50602, 60502, 60602, 60802, 40802,
  40702, 40801, 50602, 60602, 60601, 50800, 60700, 60800, 60403, 70402, 80302, 80402, 80602, 60602, 60502, 60601, 70402, 80402, 80401, 70600, 80500, 80600, 100402, 80402,
  80302, 80401, 100201, 90400, 100300, 100400, 100201, 110200, 120100, 120200]
set_option maxHeartbeats 0 in
theorem pD6wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 0 pD6wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 1 pD6wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 2 pD6wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 3 pD6wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 4 pD6wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 5 pD6wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 6 pD6wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 7 pD6wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 8 pD6wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 6 9 pD6wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_6 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 6 = 801 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 6 801 [pD6wconee0, pD6wconee1, pD6wconee2, pD6wconee3, pD6wconee4, pD6wconee5, pD6wconee6, pD6wconee7, pD6wconee8, pD6wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD6wconep0
    | 1, _ => pD6wconep1
    | 2, _ => pD6wconep2
    | 3, _ => pD6wconep3
    | 4, _ => pD6wconep4
    | 5, _ => pD6wconep5
    | 6, _ => pD6wconep6
    | 7, _ => pD6wconep7
    | 8, _ => pD6wconep8
    | 9, _ => pD6wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_6`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD6wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_6`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD6wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_6`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD6wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_6`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD6wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_6`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD6wwall0e4 : List ℕ := [
  606]
/-- Part 5 of `wwall0_6`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD6wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_6`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD6wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_6`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD6wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_6`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD6wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_6`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD6wwall0e9 : List ℕ := [
  606]
/-- Part 10 of `wwall0_6`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD6wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_6`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD6wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_6`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD6wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_6`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD6wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD6wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 0 pD6wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 1 pD6wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 2 pD6wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 3 pD6wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 4 pD6wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 5 pD6wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 6 pD6wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 7 pD6wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 8 pD6wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 9 pD6wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 10 pD6wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 11 pD6wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 12 pD6wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 6 13 pD6wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_6 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 6 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 6 1 [pD6wwall0e0, pD6wwall0e1, pD6wwall0e2, pD6wwall0e3, pD6wwall0e4, pD6wwall0e5, pD6wwall0e6, pD6wwall0e7, pD6wwall0e8, pD6wwall0e9, pD6wwall0e10, pD6wwall0e11, pD6wwall0e12, pD6wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD6wwall0p0
    | 1, _ => pD6wwall0p1
    | 2, _ => pD6wwall0p2
    | 3, _ => pD6wwall0p3
    | 4, _ => pD6wwall0p4
    | 5, _ => pD6wwall0p5
    | 6, _ => pD6wwall0p6
    | 7, _ => pD6wwall0p7
    | 8, _ => pD6wwall0p8
    | 9, _ => pD6wwall0p9
    | 10, _ => pD6wwall0p10
    | 11, _ => pD6wwall0p11
    | 12, _ => pD6wwall0p12
    | 13, _ => pD6wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_6`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD6wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_6`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD6wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_6`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD6wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_6`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD6wwall1e3 : List ℕ := [
  12, 14]
/-- Part 4 of `wwall1_6`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD6wwall1e4 : List ℕ := [
  12, 212, 213, 114, 14, 210, 410, 411, 312, 212, 408, 608, 609, 510, 410, 606, 806, 807, 708, 608, 804, 1004, 1005, 906,
  806, 1002, 1202, 1203, 1104, 1004, 1401, 1302, 1202, 212, 112, 211, 410, 310, 409, 608, 508, 607, 806, 706, 805, 1004, 904, 1003,
  1202, 1102, 1201]
/-- Part 5 of `wwall1_6`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD6wwall1e5 : List ℕ := [
  120000, 140000]
/-- Part 6 of `wwall1_6`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD6wwall1e6 : List ℕ := [
  12, 20012, 20013, 10014, 14, 20010, 40010, 40011, 30012, 20012, 40008, 60008, 60009, 50010, 40010, 60006, 80006, 80007, 70008, 60008, 80004, 100004, 100005, 90006,
  80006, 100002, 120002, 120003, 110004, 100004, 120000, 140000, 140001, 130002, 120002, 10012, 20012, 20011, 30010, 40010, 40009, 50008, 60008, 60007, 70006, 80006, 80005, 90004,
  100004, 100003, 110002, 120002, 120001]
/-- Part 7 of `wwall1_6`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD6wwall1e7 : List ℕ := [
  12, 20012, 20013, 10014, 14, 20010, 40010, 40011, 30012, 20012, 40008, 60008, 60009, 50010, 40010, 60006, 80006, 80007, 70008, 60008, 80004, 100004, 100005, 90006,
  80006, 100002, 120002, 120003, 110004, 100004, 120000, 140000, 140001, 130002, 120002, 10012, 20012, 20011, 30010, 40010, 40009, 50008, 60008, 60007, 70006, 80006, 80005, 90004,
  100004, 100003, 110002, 120002, 120001]
/-- Part 8 of `wwall1_6`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD6wwall1e8 : List ℕ := [
  120000, 140000]
/-- Part 9 of `wwall1_6`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD6wwall1e9 : List ℕ := [
  606, 20606, 30606, 20606, 30606, 20606, 40404, 60404, 70404, 60404, 70404, 60404, 80202, 100202, 110202, 100202, 110202, 100202, 120000, 140000, 10606, 20606, 10606, 20606,
  40606, 20606, 50404, 60404, 50404, 60404, 80404, 60404, 90202, 100202, 90202, 100202, 120202, 100202]
/-- Part 10 of `wwall1_6`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD6wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_6`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD6wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_6`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD6wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_6`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD6wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_6`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD6wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_6`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD6wwall1e15 : List ℕ := [
  12, 14]
/-- Part 16 of `wwall1_6`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD6wwall1e16 : List ℕ := [
  12, 212, 213, 114, 14, 210, 410, 411, 312, 212, 408, 608, 609, 510, 410, 606, 806, 807, 708, 608, 804, 1004, 1005, 906,
  806, 1002, 1202, 1203, 1104, 1004, 1401, 1302, 1202, 212, 112, 211, 410, 310, 409, 608, 508, 607, 806, 706, 805, 1004, 904, 1003,
  1202, 1102, 1201]
/-- Part 17 of `wwall1_6`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD6wwall1e17 : List ℕ := [
  120000, 140000]
/-- Part 18 of `wwall1_6`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD6wwall1e18 : List ℕ := [
  20012, 20013, 10014, 20010, 40010, 40011, 30012, 20012, 40008, 60008, 60009, 50010, 40010, 60006, 80006, 80007, 70008, 60008, 80004, 100004, 100005, 90006, 80006, 100002,
  120002, 120003, 110004, 100004, 120000, 140000, 140001, 130002, 120002, 10012, 20012, 20011, 30010, 40010, 40009, 50008, 60008, 60007, 70006, 80006, 80005, 90004, 100004, 100003,
  110002, 120002, 120001]
/-- Part 19 of `wwall1_6`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD6wwall1e19 : List ℕ := [
  120000, 140000]
/-- Part 20 of `wwall1_6`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD6wwall1e20 : List ℕ := [
  20012, 20013, 10014, 20010, 40010, 40011, 30012, 20012, 40008, 60008, 60009, 50010, 40010, 60006, 80006, 80007, 70008, 60008, 80004, 100004, 100005, 90006, 80006, 100002,
  120002, 120003, 110004, 100004, 120000, 140000, 140001, 130002, 120002, 10012, 20012, 20011, 30010, 40010, 40009, 50008, 60008, 60007, 70006, 80006, 80005, 90004, 100004, 100003,
  110002, 120002, 120001]
/-- Part 21 of `wwall1_6`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD6wwall1e21 : List ℕ := [
  606, 20606, 30606, 20606, 30606, 20606, 40404, 60404, 70404, 60404, 70404, 60404, 80202, 100202, 110202, 100202, 110202, 100202, 120000, 140000, 10606, 20606, 10606, 20606,
  40606, 20606, 50404, 60404, 50404, 60404, 80404, 60404, 90202, 100202, 90202, 100202, 120202, 100202]
set_option maxHeartbeats 0 in
theorem pD6wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 0 pD6wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 1 pD6wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 2 pD6wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 3 pD6wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 4 pD6wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 5 pD6wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 6 pD6wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 7 pD6wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 8 pD6wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 9 pD6wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 10 pD6wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 11 pD6wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 12 pD6wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 13 pD6wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 14 pD6wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 15 pD6wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 16 pD6wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 17 pD6wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 18 pD6wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 19 pD6wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 20 pD6wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD6wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 6 21 pD6wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_6 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 6 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 6 1 [pD6wwall1e0, pD6wwall1e1, pD6wwall1e2, pD6wwall1e3, pD6wwall1e4, pD6wwall1e5, pD6wwall1e6, pD6wwall1e7, pD6wwall1e8, pD6wwall1e9, pD6wwall1e10, pD6wwall1e11, pD6wwall1e12, pD6wwall1e13, pD6wwall1e14, pD6wwall1e15, pD6wwall1e16, pD6wwall1e17, pD6wwall1e18, pD6wwall1e19, pD6wwall1e20, pD6wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD6wwall1p0
    | 1, _ => pD6wwall1p1
    | 2, _ => pD6wwall1p2
    | 3, _ => pD6wwall1p3
    | 4, _ => pD6wwall1p4
    | 5, _ => pD6wwall1p5
    | 6, _ => pD6wwall1p6
    | 7, _ => pD6wwall1p7
    | 8, _ => pD6wwall1p8
    | 9, _ => pD6wwall1p9
    | 10, _ => pD6wwall1p10
    | 11, _ => pD6wwall1p11
    | 12, _ => pD6wwall1p12
    | 13, _ => pD6wwall1p13
    | 14, _ => pD6wwall1p14
    | 15, _ => pD6wwall1p15
    | 16, _ => pD6wwall1p16
    | 17, _ => pD6wwall1p17
    | 18, _ => pD6wwall1p18
    | 19, _ => pD6wwall1p19
    | 20, _ => pD6wwall1p20
    | 21, _ => pD6wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 6: 9624 distinct angles. -/
theorem whole_dod_6 : aw dodecahedron 6 = 9624 := by
  rw [dod_whole_regions, wcone_6, wwall0_6, wwall1_6]

end HeptaGnomon
