"""Small, hand-calculated fixtures for scripts/eventcheck.py. No estimator needed."""
import importlib.util
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest


SOURCE = Path(__file__).resolve().parents[1] / "scripts" / "eventcheck.py"
SPEC = importlib.util.spec_from_file_location("ve_eventcheck", SOURCE)
CHECK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECK)

HEADERS = {
    "panel": "id,time,cohort,y",
    "design": "event,controls,composition,scale",
    "cells": "g,event,t,base,status,nt,nc,a,b,num,den,used",
    "effects": "event,status,num,den,weight,cohorts",
}

# Times 2-5. The first cohort has no base. The last two units adopt after
# and before the observation window. Only 2, 3 and 4 are target cohorts.
PEOPLE = [
    (-3, 2, [10, 20, 15, 25]),
    (0, 3, [8, 15, 13, 2]),
    (1, 3, [2, 6, 4, 13]),
    (2, 4, [1, 4, 6, 2]),
    (3, 0, [2, 5, 8, 9]),
    (4, 6, [3, 2, 8, 8]),
    (5, 1, [7, 7, 7, 7]),
]

CELLS = {
    1: [
        "2,1,3,1,no_base,1,3,NA,NA,NA,NA,0",
        "3,1,4,2,ok,2,2,7,11,-1,1,1",
        "4,1,5,3,ok,1,2,-2,10,-7,2,1",
    ],
    -1: [
        "2,-1,1,1,reference,1,5,NA,NA,NA,NA,0",
        "3,-1,2,2,reference,2,3,NA,NA,NA,NA,0",
        "4,-1,3,3,reference,1,2,NA,NA,NA,NA,0",
    ],
    -2: [
        "2,-2,0,1,no_base,1,5,NA,NA,NA,NA,0",
        "3,-2,1,2,outside,2,3,NA,NA,NA,NA,0",
        "4,-2,2,3,ok,1,2,-3,-2,-1,1,1",
    ],
    0: [
        "2,0,2,1,no_base,1,5,NA,NA,NA,NA,0",
        "3,0,3,2,ok,2,3,11,5,23,12,1",
        "4,0,4,3,ok,1,2,2,9,-5,4,1",
    ],
    2: [
        "2,2,4,1,no_base,1,2,NA,NA,NA,NA,0",
        "3,2,5,2,ok,2,2,5,12,-7,4,1",
        "4,2,6,3,outside,1,1,NA,NA,NA,NA,0",
    ],
}
EFFECTS = {
    1: "1,ok,-11,6,3,3|4",
    -1: "-1,reference,NA,NA,0,-",
    -2: "-2,ok,-1,1,1,4",
    0: "0,ok,31,36,3,3|4",
    2: "2,ok,-7,4,2,3",
}


def panel(people, start=2):
    return [f"{unit},{year},{g},{y}" for unit, g, values in people
            for year, y in enumerate(values, start)]


class EventCheck(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.put("panel", panel(PEOPLE))
        self.put("design", [f"{e},notyet,available,2" for e in CELLS])
        self.put("cells", [row for block in CELLS.values() for row in block])
        self.put("effects", EFFECTS.values())

    def path(self, table):
        return self.folder / f"{table}.csv"

    def put(self, table, rows):
        self.path(table).write_bytes(("\n".join([HEADERS[table], *rows]) + "\n").encode())

    def accept(self, ncells, neffects):
        result = CHECK.verify(self.folder)
        self.assertEqual(result["status"], "verified")
        self.assertEqual((result["cells"], result["effects"]), (ncells, neffects))

    def reject(self, table, original, modified):
        path = self.path(table)
        data = path.read_bytes()
        changed = data.replace(original, modified, 1)
        self.assertNotEqual(data, changed)
        try:
            path.write_bytes(changed)
            with self.assertRaises(ValueError):
                CHECK.verify(self.folder)
        finally:
            path.write_bytes(data)

    def test_available_unsorted_leads_reference_and_weights(self):
        self.accept(15, 5)

    def test_common_drops_valid_cells_but_retains_their_arithmetic(self):
        order = [1, -1, 0, 2]
        self.put("design", [f"{e},notyet,common,2" for e in order])
        self.put("cells", [row[:-1] + "0" if row.startswith("4,") else row
                           for e in order for row in CELLS[e]])
        self.put("effects", ["1,ok,-1,1,2,3", EFFECTS[-1], "0,ok,23,12,2,3", EFFECTS[2]])
        self.accept(12, 4)
        self.reject("cells", b"-7,2,0", b"-7,2,1")
        self.reject("cells", b"-2,10,-7,2,0", b"NA,NA,NA,NA,0")

    def test_empty_common_support(self):
        self.put("design", ["2,notyet,common,2", "-2,notyet,common,2"])
        self.put("cells", [row[:-1] + "0" for e in (2, -2) for row in CELLS[e]])
        self.put("effects", ["2,unsupported,NA,NA,0,-", "-2,unsupported,NA,NA,0,-"])
        self.accept(6, 2)

    def test_never(self):
        self.put("design", ["0,never,available,2"])
        self.put("cells", [
            "2,0,2,1,no_base,1,1,NA,NA,NA,NA,0",
            "3,0,3,2,ok,2,1,11,3,5,4,1",
            "4,0,4,3,ok,1,1,2,3,-1,2,1",
        ])
        self.put("effects", ["0,ok,2,3,3,3|4"])
        self.accept(3, 1)

    def test_no_controls_and_status_priority(self):
        self.put("panel", panel(PEOPLE[:4]))
        self.put("design", ["2,notyet,available,1", "-1,notyet,available,1"])
        self.put("cells", [
            "2,2,4,1,no_base,1,0,NA,NA,NA,NA,0",
            "3,2,5,2,no_controls,2,0,NA,NA,NA,NA,0",
            "4,2,6,3,outside,1,0,NA,NA,NA,NA,0",
            "2,-1,1,1,reference,1,3,NA,NA,NA,NA,0",
            "3,-1,2,2,reference,2,1,NA,NA,NA,NA,0",
            "4,-1,3,3,reference,1,0,NA,NA,NA,NA,0",
        ])
        self.put("effects", ["2,unsupported,NA,NA,0,-", EFFECTS[-1]])
        self.accept(6, 2)

    def test_reference_only(self):
        self.put("design", ["-1,notyet,common,1"])
        self.put("cells", CELLS[-1])
        self.put("effects", [EFFECTS[-1]])
        self.accept(3, 1)

    def test_no_targets(self):
        self.put("panel", panel([(u, g, [0]) for u, g in enumerate((0, 1, 6, 0))]))
        self.put("design", ["0,never,common,1", "-1,never,common,1"])
        self.put("cells", [])
        self.put("effects", ["0,unsupported,NA,NA,0,-", EFFECTS[-1]])
        self.accept(0, 2)
        self.reject("cells", b"used\n", b"used\n" + CELLS[0][0].encode() + b"\n")

    def test_wide_arithmetic(self):
        lo, hi = -(1 << 63), (1 << 63) - 1
        self.put("panel", panel([(lo, 2, [lo, hi]), (0, 2, [lo, hi]),
                                 (1, 0, [hi, lo]), (hi, 0, [hi, lo])], 1))
        a = 2 * (hi - lo)
        self.put("design", [f"0,never,available,{hi}"])
        self.put("cells", [f"2,0,2,1,ok,2,2,{a},{-a},{a},{hi},1"])
        self.put("effects", [f"0,ok,{a},{hi},2,2"])
        self.accept(1, 1)

    def test_malformed_inputs(self):
        first = b"-3,2,2,10\n"
        cases = [
            ("panel", first, b""),
            ("panel", first, first + first),
            ("panel", first, b"-3,0,2,10\n"),
            ("panel", first, b"-3,2,-1,10\n"),
            ("panel", b"-3,3,2,20\n", b""),
            ("panel", b"5,5,1,7\n", b""),
            ("panel", b"1,4,3,4", b"1,4,4,4"),
            ("panel", first, b"-3,2,2,9223372036854775808\n"),
            ("panel", first, b"-3,2,2,-9223372036854775809\n"),
            ("panel", b"0,2,3,8", b"-4,2,3,8"),
            ("panel", b"id,time", b"\xef\xbb\xbfid,time"),
            ("panel", b"10\n", b"10\r\n"),
            ("design", b"1,notyet", b"-1,notyet"),
            ("design", b"1,notyet", b"9223372036854775808,notyet"),
            ("design", b"notyet", b"never"),
            ("design", b"notyet", b"unknown"),
            ("design", b"available", b"common"),
            ("design", b"available", b"fixed"),
            ("design", b"available,2", b"available,0"),
            ("design", b"available,2", b"available,3"),
            ("design", b"available,2", b"available,2.0"),
            ("design", b"notyet", b'"notyet"'),
            ("design", b"notyet", b"\xff"),
        ]
        for case in cases:
            with self.subTest(case=case):
                self.reject(*case)
        self.put("design", [])
        with self.assertRaises(ValueError):
            CHECK.verify(self.folder)

    def test_result_tampering(self):
        for table, before, after in [
            ("cells", b"g,event", b"event,g"),
            ("cells", b"2,1,3,1", b"2,1,4,1"),
            ("cells", b"no_base", b"outside"),
            ("cells", b"reference", b"ok"),
            ("cells", b"ok,2,2,7,11", b"ok,2,3,7,11"),
            ("cells", b"ok,2,2,7,11", b"ok,2,2,8,12"),
            ("cells", b"-1,1,1\n", b"-2,2,1\n"),
            ("cells", b"NA,NA,NA,NA", b"NA,NA,0,1"),
            ("cells", (CELLS[1][0] + "\n").encode(), b""),
            ("effects", b"3|4", b"4|3"),
            ("effects", b"-11,6", b"-22,12"),
            ("effects", b"-11,6", b"-9,4"),
            ("effects", b"6,3,3|4", b"6,4,3|4"),
            ("effects", b"-7,4,2,3\n", b"-7,4,2,3\n2,ok,-7,4,2,3\n"),
            ("effects", b"-7,4,2,3\n", b"-7,4,2,3,0\n"),
        ]:
            with self.subTest(table=table, before=before):
                self.reject(table, before, after)
        self.path("effects").unlink()
        with self.assertRaises(ValueError):
            CHECK.verify(self.folder)


if __name__ == "__main__":
    unittest.main()
