module

public import PeakReview.Proofs.BoxExtended.Part020

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7424 leaves, numbered 163213 through 170636 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrrrrlrllrlrrlrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cf91e0e3d1e873b19b63c0d9cb69c06e60d9d38d19adb12e98dac66b3625ad6c48d436c678cd9b91ce83686d2d99e4b98703a6b591b93c86d35b0d6c6b506d1b36371c71b2d90e67386b4cd69ad80e56ce3590db1ae90764ba6355d22d6955ad8b5251d38cda74730cd6e1ad9c1b3686cda366b4371b606b3a5a0d674b466b52e93556b220
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrlrrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9c368d5a39c6cd6366b41ce366d81b36359ad0e71b3680d99ce35b387439c6d8e8372e903b176272e46c6cd6c359ccd83669b46ccd64366d86ccd9b035a791aa9b63b0d6606ccecc5a758b46c0d99ac6cdc3639b86c1b3367386d86b93681b4d8d8dc6b61b38738d98e6c0d99cb4d68d80
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrlrrrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8f38760e786dc73836d80d9b1d8ec3738f07371e00d9ce1b61b3c371c371ce06b635cc36743666cd6c1b4cd6c6d06b70d7301b3636c761b3631b38d986cd6c3b0da636c761b4c035cc738db1b06cd8f1c739c3701b336c6c3999b3a39c0d9b1b3636c3671b31b3600
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrlrrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.r pass_lllllrrrrrlrllrlrrlrrrrl pass_lllllrrrrrlrllrlrrlrrrrr

theorem pass_lllllrrrrrlrllrlrrlrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.r pass_lllllrrrrrlrllrlrrlrrrl pass_lllllrrrrrlrllrlrrlrrrr

theorem pass_lllllrrrrrlrllrlrrlrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.r pass_lllllrrrrrlrllrlrrlrrl pass_lllllrrrrrlrllrlrrlrrr

theorem pass_lllllrrrrrlrllrlrrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.r pass_lllllrrrrrlrllrlrrlrl pass_lllllrrrrrlrllrlrrlrr

theorem pass_lllllrrrrrlrllrlrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l pass_lllllrrrrrlrllrlrrll pass_lllllrrrrrlrllrlrrlr

theorem pass_lllllrrrrrlrllrlrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e35b8366c371cd873366b606d8d6c0d99b93a39839c6d8e1ce39c1cda3b0d9ad8760dc786d8ec06b98d68dc9d0d7319b398db06d2e472da70d6c80d731a74c6d3369b0d4d731a1b3961acb593596b2360
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cdc71b637380dc7339b6039d8736c1ccd9b0e6738e60d9b1d8dc366cc6cd8073b0e6d835b1b46b63666d8d803b91ba1af1396ce5a30d7631ada40d9db09ce36d870736c3b0ecd84d9b98761b366c3b01ae4db1635cc6d2d0e73871b3636c1ad356a8b1b39c38d9d3a1b60d66b46680d9cc71b36361a6d2da6c346cd8d9a6d0d72c366c6c34d9b31c6cd8d86a1ae4d56c86ad64d5ac88
  decide +kernel

theorem pass_lllllrrrrrlrllrlrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.r pass_lllllrrrrrlrllrlrrrl pass_lllllrrrrrlrllrlrrrr

theorem pass_lllllrrrrrlrllrlrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.r pass_lllllrrrrrlrllrlrrl pass_lllllrrrrrlrllrlrrr

theorem pass_lllllrrrrrlrllrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.r pass_lllllrrrrrlrllrlrl pass_lllllrrrrrlrllrlrr

theorem pass_lllllrrrrrlrllrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l pass_lllllrrrrrlrllrll pass_lllllrrrrrlrllrlr

theorem pass_lllllrrrrrlrllrrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d8cdc736c1e0dc73723a6bc41e1ae68d96b343436c71ce36c6d836c1ce3a6bb11d35d8836c39a7346b34d6686cd680e6e8736c1e1cdb3838dc706b4dc5396e31b362d4355b3394e950e4d5aca711b68db436b61b399b380e6e0d9b3c1b371b81ad939c6b70e81cdd0d74d40e5b631b3638d991cb6c70d6c66cd5a886e370e371c7239727514e678e1c738d8d9c1cb93568d3506d8e86cd8cd371b619a356b4c8ea40
  decide +kernel

theorem pass_lllllrrrrrlrllrrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cdb83b60d9b1cdb0db8f06ce71d80766c0d9b9c1b37381b368db86dc1b39b1d8371cd8ec039b360366c736c36e41da706cd8d9c6cdc6c3a1b8f0d9ce369b907606d725d920ec86e3636c6d86e70dce035ada360d9b1ce3c36738dc9b90760e71e1b399b4d83b035b361d1d9b09ad9b0e8d6cd841ad9b00
  decide +kernel

theorem pass_lllllrrrrrlrllrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.l pass_lllllrrrrrlrllrrll pass_lllllrrrrrlrllrrlr

theorem pass_lllllrrrrrlrllrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e4e5b70c35c9ccdce1c0e5cdc31b8f47a0cf91b5e21d3c5ca35c9b62d9d106e06e3367a3d070e66e8d86735d8c39b90d6d8c6cb99d2e9186b6c635ad20d9b00
  decide +kernel

theorem pass_lllllrrrrrlrllrrrrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce70d9e3c0d9ce1d8ec37386e700d9ce39b06cd9b81ce366b46cd6839c6cdb01d396d8e0e9b90e5ce1ad8ce71cc6b41cb9c35ad301b8e6d8760dc6e3b039c7662738ec4366e1b9c36c39ce1b3b1e01b370da71b635cc06cdb0d9b60f1c6ce1e8e366c6e06cd8db386dc1ae4d680d9b61b36c1ad35b30d9a6e36367000
  decide +kernel

theorem pass_lllllrrrrrlrllrrrrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x739c3673c0d9ce1cf0e7603738e706ce71cd81cd8db1b3706ce71b80e6c6d36730d9ce39c01ce5b630e9cb6c7035b1b370e371b86dc072e636763c1c78f0f361b60d9e8e00739b61d8371cdb0ec0d9c766278e3b310db1b9c3c37386cdc06cdc37386d86e70d9d8ec01b3639d871b8dc1cb64366c6cd8763b0dc9b90f47a1d636b603671b64db3836800
  decide +kernel

theorem pass_lllllrrrrrlrllrrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.l pass_lllllrrrrrlrllrrrrll pass_lllllrrrrrlrllrrrrlr

theorem pass_lllllrrrrrlrllrrrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce39b60dc73b81ce781b8ec6e7039e1b5b0e72e70039c736c1ce3b87703678f039c6e70dce078f0e72e7073973800
  decide +kernel

theorem pass_lllllrrrrrlrllrrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.r pass_lllllrrrrrlrllrrrrl pass_lllllrrrrrlrllrrrrr

theorem pass_lllllrrrrrlrllrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.r pass_lllllrrrrrlrllrrrl pass_lllllrrrrrlrllrrrr

theorem pass_lllllrrrrrlrllrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r pass_lllllrrrrrlrllrrl pass_lllllrrrrrlrllrrr

theorem pass_lllllrrrrrlrllr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r pass_lllllrrrrrlrllrl pass_lllllrrrrrlrllrr

theorem pass_lllllrrrrrlrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.l pass_lllllrrrrrlrlll pass_lllllrrrrrlrllr

theorem pass_lllllrrrrrlrlrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b8dc371ce39d81b8e673a0366da36d036c6e70738e6e706db039e1cdcc36d8073a39b435c9d8ce738706b98e96b9c38035b1ae46d3721ad98e35b386b583699b35a38399b4e1ad6c606b369c7306e2d371c68db1b365c86db06cb1b6366cd0db60d960d5a9b4b2e5a40
  decide +kernel

theorem pass_lllllrrrrrlrlrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x73c371cce7606e39c73b00d9b8db40e74738e7707b039c7373836d806e37437272db8706b93c5b9c38035b1b63391adc3a5c86cec6dc0db0d9b936ce06cdb1b680d9726cb670d35b1a1ad61ab5356a2366d8dc1b61b37386d8366e8dc06b3a6730d8d69ab51c06b63976269ae936078b4f168db1b356c8770729b6366cb6436d83960d5a9cab71640
  decide +kernel

theorem pass_lllllrrrrrlrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l.r pass_lllllrrrrrlrlrl pass_lllllrrrrrlrlrr

theorem pass_lllllrrrrrlrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.l pass_lllllrrrrrlrll pass_lllllrrrrrlrlr

theorem pass_lllllrrrrrlrrll : extended.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e4d8d8e71cda36d81ce371b606d8ec3673398766839d86d8eb00d9e2ec4e5d88e9749d2e90397272e46c6d366cc36cd835b1b38e69b06d9b036d1b686cd6c36cd80d66d8d8d9c1d986cce71c9b46ad0ecc1b35a3b30d66ccd876601b3c5c9e2e474ae940
  decide +kernel

theorem pass_lllllrrrrrlrrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6dc8d8d9cdb83b60738d9b9c1b6c07363b60d9a763ce0dd89bb10766c0db1db06ccf38786e4d836cd803bc5d88dd2e90372e46c6cd8de26e7073c3ad84d9e1b63b00ecd8366c768bb1371c7623b36179c26da38dad1c0766c0d9b1b63639c7386d81b66c1b3639c727346e38ec70e71c836cd80d9a6cdb0ec3b36136d1d86d6c3a0ecc5d989d62e90766c1b33b3617989b66c38ec474ba4e97483b306ccd9e1b6386e39c1cba4d720db343666da38ec4dc71d88e95d2876601b378b91b940
  decide +kernel

theorem pass_lllllrrrrrlrrl : extended.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.r.l pass_lllllrrrrrlrrll pass_lllllrrrrrlrrlr

theorem pass_lllllrrrrrlrrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6dc366e70dcdc03cde40d9b9721af44d788ec6e7076c1b63726c72f135c83b6074dcc36d836c73369b06db007366e5c80ec6cdcf06e701cd9e4dc81b3635c9b46e8db4366b61b6c0f1b86d8db00e6ce5c9cb900
  decide +kernel

theorem pass_lllllrrrrrlrr : extended.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r.r pass_lllllrrrrrlrrl pass_lllllrrrrrlrrr

theorem pass_lllllrrrrrlr : extended.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l.r pass_lllllrrrrrlrl pass_lllllrrrrrlrr

theorem pass_lllllrrrrrl : extended.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.l pass_lllllrrrrrll pass_lllllrrrrrlr
