module

public import PeakReview.Proofs.BoxExtended.Part036

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7944 leaves, numbered 285999 through 293942 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrllrlrrllrllrllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6cf1b1e1be06b7a03c5a6d1cb39a378e7039ae9ad00eb46ce6678f0f81ba74603ad1ad3721d8ead6036731cce61d8d9cc1d9b0d9b1cce0ec759c035ac6e71c86d6b4d41ce37073ca37435c1cd39c3c73878f0374d68f40da72b9721b5ab035ac72ce71c86d59ab506e3b01e4b4d9733d0e1cb5b34d4706cb56b4d6870d7481cb4d68e67272d0e5c6b1ac9ae38dc639c71b300
  decide +kernel

theorem pass_llrllrllrlrrllrllrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.l pass_llrllrllrlrrllrllrlll pass_llrllrllrlrrllrllrllr

theorem pass_llrllrllrlrrllrllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4e8e9359ac6e71c8cd9c1bc633670e96c0e8d9c6c6cd1cce6399c872b5a6b46b4e0372d8e35a45aae5a6a3a835e52d8d68d69c19aae5a6a3ca1e52e90
  decide +kernel

theorem pass_llrllrllrlrrllrllrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l pass_llrllrllrlrrllrllrll pass_llrllrllrlrrllrllrlr

theorem pass_llrllrllrlrrllrllrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cdb1c78c6e33986d8e3b18db1c78c0eb436b4d4e67272d070d9ccd35a3b19c9cb41e1b5ab43836733b1c369c7630f31b3a60761bc67272d1d339399c83c1b36c6731cce46d33c63b19c83b0dcb4d4e5a6b41c0
  decide +kernel

theorem pass_llrllrllrlrrllrllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r pass_llrllrllrlrrllrllrl pass_llrllrllrlrrllrllrr

theorem pass_llrllrllrlrrllrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l pass_llrllrllrlrrllrlll pass_llrllrllrlrrllrllr

theorem pass_llrllrllrlrrllrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b39399c8f273390d9b3a747a0d86ceb47a0d8d9aad69a870766c3b3a744d80
  decide +kernel

theorem pass_llrllrllrlrrllrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4d9d9c359b6383b1da701ba6a60eb47a1d8d9b6383d9c06e9ad1e81b3636c71b8e1b8e3986ce36c70db1c763036ab603af613686cd8ea71da70da71b6383b1b36981b980d9d68d9ad0f66c0e3ac6cd987cc1e3c3d68076366b43d9b038ec6cd9c1ecc1bd680d69d1b926cd8df066ce0df066ce1e52e701c6ccd8d9a399b31b339835b35a35a700766c3f169b43c5a6d1b3939b0de39c0d9ce9ad00fc5f09bd103ad1d35c84f31cce61f30766c35a72d080
  decide +kernel

theorem pass_llrllrllrlrrllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.r pass_llrllrllrlrrllrlrl pass_llrllrllrlrrllrlrr

theorem pass_llrllrllrlrrllrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l pass_llrllrllrlrrllrll pass_llrllrllrlrrllrlr

theorem pass_llrllrllrlrrllrrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad3968d69cb435e89b1aacd69ad1d35a0e1b3a6b474e83639aad5a8706cd9d3a3d070d7a271b35a6a74d4380
  decide +kernel

theorem pass_llrllrllrlrrllrrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3b34dec21ad3727361bc781aec6b474e8075a3e2f84de881d68eb90f5a0798d9cc3b1e60eb47666c1eb00f66c17b09f30bd8478f0f0d35e88e5a73391ae71ce06cd5a9ad35a039c7278d86f1e06ba674e81b4f2e436d69a80d9e3639c3c7387c0dd35a3d01ce2f84de88d66cd1ce393c7381b5a6a74d68035a6b91ae4f21d5d8ec2c35a6cce6c6c9d8d6c1c0399cc73391b398e6721b363666c399b1cb0eb386b3671c00
  decide +kernel

theorem pass_llrllrllrlrrllrrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7ad0b3d9c17c239731cb91cb98e86b3639c66b78f00df066cd1b9723366d806f1c8738f18d9c6c399d8e1b4cec60e9d1d3875b0d69ad80366b91ad35c8759ac366f8336701c6cd9c3666cc3b31b3660f1ce1d8eb407938e4d9e39c19b361e52dc1b962d9c39683a399a6a6d339399a1cad69ac6b480
  decide +kernel

theorem pass_llrllrllrlrrllrrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.l pass_llrllrllrlrrllrrlrll pass_llrllrllrlrrllrrlrlr

theorem pass_llrllrllrlrrllrrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1af31e61ec0ec373393c672399c9cce41d836733b1c3b1c78e0f4c738ec701ea706e669ccd1d8ce4ec6720ec0d9c6d9cc7339879367303a1aec7a61ec0ec373398ec672399cc733981d80
  decide +kernel

theorem pass_llrllrllrlrrllrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r pass_llrllrllrlrrllrrlrl pass_llrllrllrlrrllrrlrr

theorem pass_llrllrllrlrrllrrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l pass_llrllrllrlrrllrrll pass_llrllrllrlrrllrrlr

theorem pass_llrllrllrlrrllrrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8ebd84e83d83d684e9e61e87ad08
  decide +kernel

theorem pass_llrllrllrlrrllrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r pass_llrllrllrlrrllrrl pass_llrllrllrlrrllrrr

theorem pass_llrllrllrlrrllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r pass_llrllrllrlrrllrl pass_llrllrllrlrrllrr

theorem pass_llrllrllrlrrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l pass_llrllrllrlrrlll pass_llrllrllrlrrllr

theorem pass_llrllrllrlrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e9ad1d3a0e36ad4d5a8636b4e5a35a6b41c6d59ab50e0d9c6d69ad1ad35a0e1ce9d1e838e6b4d68d69cb41c0
  decide +kernel

theorem pass_llrllrllrlrrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l pass_llrllrllrlrrll pass_llrllrllrlrrlr

theorem pass_llrllrllrlrrrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d35d9e3c3c7c10da6cd9b1cd87c36760f1db003b361d9ce8f43d840eb4767b0e760fa0f841eb600ff850a6b373b0f0f6c11b8e5c9b3661b63b0ec78366d86d8ec01e71e387639c1d36c3b1d83d87b00d9ad399c8ec71c9b63b0ec700763669ad8d9b0ec6cd83b61b36c1d8eb600f8f0b1ad9c731cd8e706d8db0ec783b61ec007e85f08d9d8ec3b1d83d8763b03c7278f403cdb0e9d0b46bb1c72763b0e9c1a83aed1db0587ec3c2c00
  decide +kernel

theorem pass_llrllrllrlrrrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b398d9b39723b1c76386d8f0ec701cd9ae5a06cdac72cec71c8373606d39c72738e706d8ec36c760ed86d36c0366d63c71c9d8f0ec700d9cb939c7383b1c78e1b63b0ec7806cda72b97201add3a3a70635e5235e9626e43673b0ec760f473b039f01aec71c9d8e8ec706e581b3b1c76386d8ec3b1c1b9435ae58e00
  decide +kernel

theorem pass_llrllrllrlrrrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b4e9b39c73878e707b0e9d83c76c01f1cf07e078e760fb00d9e38f1c39c78e0ec761d8e1d8ec3b1d801fc2f843b1e7878f078e781ec3b1d83c73b001cdbe830fc3e831ad74e8e9d0703d87ec3b1d83ec0d00
  decide +kernel

theorem pass_llrllrllrlrrrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.l pass_llrllrllrlrrrlrll pass_llrllrllrlrrrlrlr

theorem pass_llrllrllrlrrrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c77c2f841f07d08d69b399e3c3e039b3972738f1c03672cdc8f1e1d8f07c3c7601cd9cb93c71e38035ac6cd9b473c3c783e1cf006cf1ce1e1e3b60f80d9b35a3c7878e1e3c36c7800d6b1ad74e8e9d061ae7a39d0635ba71d221cd7b0e9d83d1ec0d835f60b46cec761d8e1cec3b1d81b9800
  decide +kernel

theorem pass_llrllrllrlrrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r pass_llrllrllrlrrrlrl pass_llrllrllrlrrrlrr

theorem pass_llrllrllrlrrrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.r.l pass_llrllrllrlrrrll pass_llrllrllrlrrrlr

theorem pass_llrllrllrlrrrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d9b1ce1dc39ce0f1dc0366c6d36a371b86f0dc1ce39c3671b80366cd8d9b0f1cec1ec39d81cdc3d1ec01b363669ad3586e3c371e0e761b873b0dc00f8f0c6cda9b6686cd9c39c6ce0e6ce1b8dc6e006e6c78f078fa0fa0366c6b4d68d9a6ce60d9c6ce1b3b0d9c1ad8db1b60ed86cdb000
  decide +kernel

theorem pass_llrllrllrlrrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.r pass_llrllrllrlrrrl pass_llrllrllrlrrrr

theorem pass_llrllrllrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r pass_llrllrllrlrrl pass_llrllrllrlrrr

theorem pass_llrllrllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r pass_llrllrllrlrl pass_llrllrllrlrr

theorem pass_llrllrllrl : extended.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l pass_llrllrllrll pass_llrllrllrlr

theorem pass_llrllrllrrl : extended.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b6366bc71cc0dc6d836c736a1b8dc0e6c6d63c7878e1ec370f87806d8d9ace67206d8d9cad0da6d80e5c9ccd1cad46ce37949b4749e5c9e38e46e9d1d20d9b4e83b38741d439a71ada71c8c359b49b33903b561789ca6d5a9ad350e3b18ec5c874b92ba5c6b1ac9aad58e56ce358d66c0db54367651c367471ac1e5d94946ab54f2cd21b6669a8b47652d3503c6e1e386ccdc46d8db0db1b60d9b1b381cccd9b18d5cc8da6c6d62734da391acd366606b4d4e5c9ad0dd2ca0
  decide +kernel

theorem pass_llrllrllrrrl : extended.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b6c370e6e1ce0d9cd72d073706ce6d8366e0369a6b3586ce3967638e9c1c399b5a23671b9c72386cd8e980e5c9cb4762e4f1721cb92cd99b27a38e63c71b07d25c86cd56ccd3506d5a8b61b669a8cd8e580
  decide +kernel

theorem pass_llrllrllrrrrllll : extended.l.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d4f4378f036e9d03679476a835ab51e51b6a872e0d9eb09bd11b8d9b1ace1b3670d9c6ce036b4d4d69a81ad3535a6b4366b1ace1d9c3671b380dad353a6a0d9cad9c6b1acd06da03727466be16378e45ce393ac6cd8383745ce2ec6cd83872eca40e67272d1cce4e5a1b336396396935a6c6ace36361ab3a8e36396035c6c6b26ce56e363643b0dd1c39d51c6cc1e5d949d1c86ab54e573334d40
  decide +kernel
