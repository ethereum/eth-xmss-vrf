namespace Ethereum.PostQuantum.Xmss;

/// <summary>A checked native validation or cryptographic error from lean-xmss.</summary>
public sealed class LeanXmssException : Exception
{
    internal LeanXmssException(string message) : base(message)
    {
    }
}
